-- Prove2me | solution 1 for OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7285_1_792_s845
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T06:56:42.298633+00:00
-- url     : https://prove2.me/submissions/5ac4a00e-3e45-4d3f-82d2-cbb1beb9ad93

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
import Theorems.hex_54.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_s845
import Theorems.hex_d3.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_s845
import Theorems.hex_63.hex_59.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_s845
import Theorems.hex_15.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_s845
import Theorems.hex_f7.hex_4c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_s845
import Theorems.hex_7a.hex_58.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift_s845
import Theorems.hex_db.hex_76.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s845
import Theorems.hex_02.hex_4a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_logTwo_s845
import Theorems.hex_c7.hex_a1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s845
import Theorems.hex_22.hex_ed.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear_s845
import Theorems.hex_2f.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_s845
import Theorems.hex_a5.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_s845
import Theorems.hex_29.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s845
import Theorems.hex_f6.hex_5e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_add_s845
import Theorems.hex_e3.hex_86.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_mul_s845
import Theorems.hex_f6.hex_4f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_s845
import Theorems.hex_67.hex_fc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s845
import Theorems.hex_7f.hex_40.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s845
import Theorems.hex_fb.hex_71.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s845
import Theorems.hex_06.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_s845
import Theorems.hex_ad.hex_40.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s845
import Theorems.hex_d6.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s845
import Theorems.hex_e7.hex_a3.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s845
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
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.zhatFact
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

private theorem ec98938_7285_1_21 :
    ∀ (M : Nat), @Eq Real (ec98938_7285_1_16 M) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_16 M) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 (ec98938_7285_1_16 M)

private theorem ec98938_7285_1_31 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_s845 Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 1)

private theorem ec98938_7285_1_50 :
    ∀ (M : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) M ec98938_7285_1_27)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast M) (@Nat.cast Real Real.instNatCast ec98938_7285_1_27)) :=
  fun (M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add_s845 M ec98938_7285_1_27

private theorem ec98938_7285_1_53 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 32) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_s845 Bool.true (nat_lit 32) (nat_lit 5) (nat_lit 2) ((by decide +kernel))

private theorem ec98938_7285_1_56 :
    ∀ (M : Nat), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec98938_7285_1_27) (@Nat.cast Real Real.instNatCast M) :=
  fun (M : Nat) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe_s845 ec98938_7285_1_27 M hM

private theorem ec98938_7285_1_60 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1024) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_s845 Bool.true (nat_lit 1024) (nat_lit 10) (nat_lit 2) ((by decide +kernel))

private theorem ec98938_7285_1_64 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec98938_7285_1_52), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7285_1_52 s ec98938_7285_1_52 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 12) ec98938_7285_1_52

private theorem ec98938_7285_1_65 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec98938_7285_1_52) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7285_1_52 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7285_1_52 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 12) ec98938_7285_1_52

private theorem ec98938_7285_1_67 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec98938_7285_1_52) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec98938_7285_1_52 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec98938_7285_1_52 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec98938_7285_1_52 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec98938_7285_1_52 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 12) ec98938_7285_1_52

private theorem ec98938_7285_1_68 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec98938_7285_1_52) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7285_1_52 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec98938_7285_1_52 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_52 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 12) ec98938_7285_1_52

private theorem ec98938_7285_1_71 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec98938_7285_1_52) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7285_1_52 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec98938_7285_1_52 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_52 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 12) ec98938_7285_1_52

private theorem ec98938_7285_1_113 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_13 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec98938_7285_1_13 s) ec98938_7285_1_26)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec98938_7285_1_13 s) ec98938_7285_1_26)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec98938_7285_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_13 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_13 s) → @LE.le Real Real.instLE (ec98938_7285_1_13 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec98938_7285_1_13 s) ec98938_7285_1_26) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s845 Bool.true (ec98938_7285_1_13 s) ec98938_7285_1_26 ((by decide +kernel))).2

private theorem ec98938_7285_1_118 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec98938_7285_1_13 s) ec98938_7285_1_26)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec98938_7285_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_13 s))) :=
  fun (s : Nat) ↦ (ec98938_7285_1_113 s).2.1

private theorem ec98938_7285_1_138 :
    ∀ (s M : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_13 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_119 M) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_13 s) (ec98938_7285_1_119 M))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_13 s) → @LT.lt Real Real.instLT (ec98938_7285_1_119 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_13 s) (ec98938_7285_1_119 M)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec98938_7285_1_13 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_119 M) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_13 s) (ec98938_7285_1_119 M)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec98938_7285_1_13 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec98938_7285_1_119 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_13 s) (ec98938_7285_1_119 M))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_13 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_119 M) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_13 s) (ec98938_7285_1_119 M))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_13 s) → @LE.le Real Real.instLE (ec98938_7285_1_119 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_13 s) (ec98938_7285_1_119 M)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec98938_7285_1_13 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_119 M) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_13 s) (ec98938_7285_1_119 M)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec98938_7285_1_13 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec98938_7285_1_119 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_13 s) (ec98938_7285_1_119 M))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_13 s) → @LE.le Real Real.instLE (ec98938_7285_1_13 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_13 s) (ec98938_7285_1_119 M)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_119 M) → @LE.le Real Real.instLE (ec98938_7285_1_119 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_13 s) (ec98938_7285_1_119 M)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_13 s) (ec98938_7285_1_119 M)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_13 s) (ec98938_7285_1_119 M))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_13 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_119 M)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_13 s) (ec98938_7285_1_119 M)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_13 s) (ec98938_7285_1_119 M))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_13 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_119 M)))))))))))))) :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true (ec98938_7285_1_13 s) (ec98938_7285_1_119 M)

private theorem ec98938_7285_1_152 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec98938_7285_1_125 (ec98938_7285_1_13 s)) (ec98938_7285_1_13 s) Bool.false (nat_lit 32) (nat_lit 1) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_s845 ec98938_7285_1_125 (ec98938_7285_1_13 s) Bool.false (nat_lit 32) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 32))

private theorem ec98938_7285_1_164 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec98938_7285_1_134) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec98938_7285_1_38)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 ec98938_7285_1_134 ec98938_7285_1_38 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo_s845

private theorem ec98938_7285_1_168 :
    ∀ (s : Nat) (R : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_158 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_158 s) R)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_158 s) → @LT.lt Real Real.instLT R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_158 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec98938_7285_1_158 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_158 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec98938_7285_1_158 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_158 s) R)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_158 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_158 s) R)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_158 s) → @LE.le Real Real.instLE R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_158 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec98938_7285_1_158 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_158 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec98938_7285_1_158 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_158 s) R)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_158 s) → @LE.le Real Real.instLE (ec98938_7285_1_158 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_158 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LE.le Real Real.instLE R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_158 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_158 s) R) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_158 s) R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_158 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true R))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_158 s) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_158 s) R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_158 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true R))))))))))))) :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true (ec98938_7285_1_158 s) R

private theorem ec98938_7285_1_174 :
    ∀ (s M : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec98938_7285_1_110 M) (ec98938_7285_1_133 s M))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec98938_7285_1_110 M)) (@Nat.cast Real Real.instNatCast (ec98938_7285_1_133 s M))) :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add_s845 (ec98938_7285_1_110 M) (ec98938_7285_1_133 s M)

private theorem ec98938_7285_1_190 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) ec98938_7285_1_183), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 s ec98938_7285_1_183 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 140) ec98938_7285_1_183

private theorem ec98938_7285_1_192 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) ec98938_7285_1_183) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 140) ec98938_7285_1_183

private theorem ec98938_7285_1_193 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) ec98938_7285_1_183) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 140) ec98938_7285_1_183

private theorem ec98938_7285_1_194 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) ec98938_7285_1_183) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 140) ec98938_7285_1_183

private theorem ec98938_7285_1_214 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec98938_7285_1_127 (ec98938_7285_1_131 s)) (ec98938_7285_1_131 s) Bool.false (nat_lit 1024) (nat_lit 1) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_s845 ec98938_7285_1_127 (ec98938_7285_1_131 s) Bool.false (nat_lit 1024) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 1024))

private theorem ec98938_7285_1_220 :
    ∀ (s : Nat), @Eq Real (ec98938_7285_1_216 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_216 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 (ec98938_7285_1_216 s)

private theorem ec98938_7285_1_229 :
    ∀ (s M : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec98938_7285_1_202 s M)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec98938_7285_1_202 s M))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec98938_7285_1_202 s M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  fun (s M : Nat) ↦ ec98938_7285_1_31 (ec98938_7285_1_202 s M)

private theorem ec98938_7285_1_232 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132) ec98938_7285_1_23 (ec98938_7285_1_201 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132) ec98938_7285_1_23 (ec98938_7285_1_201 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_23 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 132) ec98938_7285_1_23 (ec98938_7285_1_201 s)

private theorem ec98938_7285_1_233 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132) ec98938_7285_1_23 (ec98938_7285_1_201 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132) ec98938_7285_1_23 (ec98938_7285_1_201 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_23 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 132) ec98938_7285_1_23 (ec98938_7285_1_201 s)

private theorem ec98938_7285_1_235 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132) ec98938_7285_1_23 (ec98938_7285_1_201 s) ec98938_7285_1_23 (ec98938_7285_1_201 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 132) ec98938_7285_1_23 (ec98938_7285_1_201 s)

private theorem ec98938_7285_1_245 :
    ∀ (M : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec98938_7285_1_44 (ec98938_7285_1_208 M) ec98938_7285_1_44 (ec98938_7285_1_208 M) :=
  fun (M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 16) ec98938_7285_1_44 (ec98938_7285_1_208 M)

private theorem ec98938_7285_1_246 :
    ∀ (M d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec98938_7285_1_44 (ec98938_7285_1_208 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec98938_7285_1_44 (ec98938_7285_1_208 M)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_44 d) :=
  fun (M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 16) ec98938_7285_1_44 (ec98938_7285_1_208 M)

private theorem ec98938_7285_1_247 :
    ∀ (M d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7285_1_52 (ec98938_7285_1_207 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7285_1_52 (ec98938_7285_1_207 M) d t :=
  fun (M : Nat) ↦ ec98938_7285_1_65 (ec98938_7285_1_207 M)

private theorem ec98938_7285_1_248 :
    ∀ (M d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec98938_7285_1_44 (ec98938_7285_1_208 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec98938_7285_1_44 (ec98938_7285_1_208 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_44 d) :=
  fun (M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 16) ec98938_7285_1_44 (ec98938_7285_1_208 M)

private theorem ec98938_7285_1_250 :
    ∀ (M d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec98938_7285_1_44 (ec98938_7285_1_208 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec98938_7285_1_44 (ec98938_7285_1_208 M) d t :=
  fun (M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 16) ec98938_7285_1_44 (ec98938_7285_1_208 M)

private theorem ec98938_7285_1_251 :
    ∀ (M d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7285_1_52 (ec98938_7285_1_207 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec98938_7285_1_52 (ec98938_7285_1_207 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_52 d) :=
  fun (M : Nat) ↦ ec98938_7285_1_68 (ec98938_7285_1_207 M)

private theorem ec98938_7285_1_252 :
    ∀ (M : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7285_1_52 (ec98938_7285_1_207 M) ec98938_7285_1_52 (ec98938_7285_1_207 M) :=
  fun (M : Nat) ↦ ec98938_7285_1_64 (ec98938_7285_1_207 M)

private theorem ec98938_7285_1_254 :
    ∀ (M d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7285_1_52 (ec98938_7285_1_207 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec98938_7285_1_52 (ec98938_7285_1_207 M)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_52 d) :=
  fun (M : Nat) ↦ ec98938_7285_1_71 (ec98938_7285_1_207 M)

private theorem ec98938_7285_1_257 :
    ∀ (M k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_244 M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_244 M) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_244 M) (Nat.add k l) (Bool.or s t) :=
  fun (M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_7285_1_244 M)

private theorem ec98938_7285_1_258 :
    ∀ (M : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_244 M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 (ec98938_7285_1_244 M)

private theorem ec98938_7285_1_259 :
    ∀ (s : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7285_1_13 s) :=
  fun (s : Nat) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7285_1_61 (ec98938_7285_1_13 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec98938_7285_1_61 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear_s845 ec98938_7285_1_61 ec98938_7285_1_38 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 ec98938_7285_1_19))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt_s845 ec98938_7285_1_19 s hs).1

private theorem ec98938_7285_1_261 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7285_1_55 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7285_1_38 ec98938_7285_1_55 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec98938_7285_1_55 ec98938_7285_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 ec98938_7285_1_55 ec98938_7285_1_38 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 ec98938_7285_1_27)))

private theorem ec98938_7285_1_271 :
    ∀ (s M : Nat) (R : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_264 s M) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_264 s M) R)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_264 s M) → @LT.lt Real Real.instLT R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_264 s M) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec98938_7285_1_264 s M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_264 s M) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec98938_7285_1_264 s M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_264 s M) R)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_264 s M) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_264 s M) R)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_264 s M) → @LE.le Real Real.instLE R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_264 s M) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec98938_7285_1_264 s M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_264 s M) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec98938_7285_1_264 s M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_264 s M) R)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_264 s M) → @LE.le Real Real.instLE (ec98938_7285_1_264 s M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_264 s M) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) R → @LE.le Real Real.instLE R (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_264 s M) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_264 s M) R) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_264 s M) R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_264 s M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true R))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_264 s M) R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_264 s M) R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_264 s M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true R))))))))))))) :=
  fun (s M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true (ec98938_7285_1_264 s M) R

private theorem ec98938_7285_1_290 :
    ∀ (s : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec98938_7285_1_13 s) ec98938_7285_1_26) :=
  fun (s : Nat) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) ↦ (ec98938_7285_1_113 s).1 (ec98938_7285_1_259 s hs)

private theorem ec98938_7285_1_302 :
    ∀ (M : Nat), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7285_1_16 M) :=
  fun (M : Nat) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7285_1_55 (ec98938_7285_1_16 M) ec98938_7285_1_261 (ec98938_7285_1_56 M hM)

private theorem ec98938_7285_1_305 :
    ∀ (s M : Nat) (R : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_202 s M) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_182 s R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_202 s M) (ec98938_7285_1_182 s R))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_202 s M) → @LT.lt Real Real.instLT (ec98938_7285_1_182 s R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_202 s M) (ec98938_7285_1_182 s R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec98938_7285_1_202 s M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_182 s R) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_202 s M) (ec98938_7285_1_182 s R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec98938_7285_1_202 s M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec98938_7285_1_182 s R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_202 s M) (ec98938_7285_1_182 s R))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_202 s M) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_182 s R) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_202 s M) (ec98938_7285_1_182 s R))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_202 s M) → @LE.le Real Real.instLE (ec98938_7285_1_182 s R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_202 s M) (ec98938_7285_1_182 s R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec98938_7285_1_202 s M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_182 s R) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_202 s M) (ec98938_7285_1_182 s R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec98938_7285_1_202 s M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec98938_7285_1_182 s R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_202 s M) (ec98938_7285_1_182 s R))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_202 s M) → @LE.le Real Real.instLE (ec98938_7285_1_202 s M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_202 s M) (ec98938_7285_1_182 s R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec98938_7285_1_182 s R) → @LE.le Real Real.instLE (ec98938_7285_1_182 s R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_202 s M) (ec98938_7285_1_182 s R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_202 s M) (ec98938_7285_1_182 s R)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_202 s M) (ec98938_7285_1_182 s R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_202 s M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_182 s R)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_202 s M) (ec98938_7285_1_182 s R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_202 s M) (ec98938_7285_1_182 s R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_202 s M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_182 s R)))))))))))))) :=
  fun (s M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true (ec98938_7285_1_202 s M) (ec98938_7285_1_182 s R)

private theorem ec98938_7285_1_307 :
    ∀ (M : Nat) (R : Real), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero R :=
  fun (M : Nat) (R : Real) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7285_1_16 M) R (ec98938_7285_1_302 M hM) hR

private theorem ec98938_7285_1_328 :
    ∀ (s M d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4100) ec98938_7285_1_28 (ec98938_7285_1_322 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4100) ec98938_7285_1_28 (ec98938_7285_1_322 s M)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_28 d) :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 4100) ec98938_7285_1_28 (ec98938_7285_1_322 s M)

private theorem ec98938_7285_1_330 :
    ∀ (s M : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4100) ec98938_7285_1_28 (ec98938_7285_1_322 s M) ec98938_7285_1_28 (ec98938_7285_1_322 s M) :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 4100) ec98938_7285_1_28 (ec98938_7285_1_322 s M)

private theorem ec98938_7285_1_331 :
    ∀ (s M d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4100) ec98938_7285_1_28 (ec98938_7285_1_322 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4100) ec98938_7285_1_28 (ec98938_7285_1_322 s M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_28 d) :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 4100) ec98938_7285_1_28 (ec98938_7285_1_322 s M)

private theorem ec98938_7285_1_333 :
    ∀ (s M d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7285_1_52 (ec98938_7285_1_324 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec98938_7285_1_52 (ec98938_7285_1_324 s M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_52 d) :=
  fun (s M : Nat) ↦ ec98938_7285_1_68 (ec98938_7285_1_324 s M)

private theorem ec98938_7285_1_334 :
    ∀ (s M d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7285_1_52 (ec98938_7285_1_324 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec98938_7285_1_52 (ec98938_7285_1_324 s M)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_52 d) :=
  fun (s M : Nat) ↦ ec98938_7285_1_71 (ec98938_7285_1_324 s M)

private theorem ec98938_7285_1_335 :
    ∀ (s M : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7285_1_52 (ec98938_7285_1_324 s M) ec98938_7285_1_52 (ec98938_7285_1_324 s M) :=
  fun (s M : Nat) ↦ ec98938_7285_1_64 (ec98938_7285_1_324 s M)

private theorem ec98938_7285_1_336 :
    ∀ (s M d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7285_1_52 (ec98938_7285_1_324 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7285_1_52 (ec98938_7285_1_324 s M) d t :=
  fun (s M : Nat) ↦ ec98938_7285_1_65 (ec98938_7285_1_324 s M)

private theorem ec98938_7285_1_338 :
    ∀ (s M k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_337 s M) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_337 s M) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_337 s M) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_7285_1_337 s M)

private theorem ec98938_7285_1_339 :
    ∀ (s M : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_337 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 (ec98938_7285_1_337 s M)

private theorem ec98938_7285_1_348 :
    ∀ (s : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_158 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_13 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 32) (nat_lit 1))) :=
  fun (s : Nat) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_s845 Bool.true (ec98938_7285_1_158 s) (ec98938_7285_1_13 s) Bool.false (nat_lit 32) (nat_lit 1) (ec98938_7285_1_152 s) ((by decide +kernel))).1 (ec98938_7285_1_259 s hs)

private theorem ec98938_7285_1_357 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132) ec98938_7285_1_23 (ec98938_7285_1_201 s) ec98938_7285_1_2 (ec98938_7285_1_74 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 132) ec98938_7285_1_23 (ec98938_7285_1_201 s) ec98938_7285_1_2 (ec98938_7285_1_158 s) (ec98938_7285_1_74 s) (ec98938_7285_1_235 s)

private theorem ec98938_7285_1_359 :
    ∀ (s M : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M) ec98938_7285_1_69 (ec98938_7285_1_354 s M) :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M)

private theorem ec98938_7285_1_360 :
    ∀ (s M d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_69 d) :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M)

private theorem ec98938_7285_1_361 :
    ∀ (s M d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_69 d) :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M)

private theorem ec98938_7285_1_363 :
    ∀ (s M d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M) d t :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M)

private theorem ec98938_7285_1_364 :
    ∀ (s M k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_362 s M) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_362 s M) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 (ec98938_7285_1_362 s M)

private theorem ec98938_7285_1_365 :
    ∀ (s M : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_362 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_362 s M) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_362 s M) (Nat.add k l) Bool.false :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 (ec98938_7285_1_362 s M)

private theorem ec98938_7285_1_366 :
    ∀ (s M : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_362 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_362 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_7285_1_362 s M)

private theorem ec98938_7285_1_367 :
    ∀ (s M k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_362 s M) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_362 s M) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_362 s M) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_7285_1_362 s M)

private theorem ec98938_7285_1_368 :
    ∀ (M : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec98938_7285_1_44 (ec98938_7285_1_208 M) ec98938_7285_1_24 (ec98938_7285_1_139 M) :=
  fun (M : Nat) ↦ ec98938_7285_1_250 M ec98938_7285_1_24 (ec98938_7285_1_119 M) (ec98938_7285_1_139 M) (ec98938_7285_1_245 M)

private theorem ec98938_7285_1_369 :
    ∀ (M : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7285_1_52 (ec98938_7285_1_207 M) ec98938_7285_1_18 (ec98938_7285_1_140 M) :=
  fun (M : Nat) ↦ ec98938_7285_1_247 M ec98938_7285_1_18 (ec98938_7285_1_119 M) (ec98938_7285_1_140 M) (ec98938_7285_1_252 M)

private theorem ec98938_7285_1_378 :
    ∀ (s : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_216 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_131 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1024) (nat_lit 1))) :=
  fun (s : Nat) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_s845 Bool.true (ec98938_7285_1_216 s) (ec98938_7285_1_131 s) Bool.false (nat_lit 1024) (nat_lit 1) (ec98938_7285_1_214 s) ((by decide +kernel))).1 (ec98938_7285_1_290 s hs)

private theorem ec98938_7285_1_385 :
    ∀ (M : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec98938_7285_1_44 (ec98938_7285_1_208 M) ec98938_7285_1_8 ec98938_7285_1_104 :=
  fun (M : Nat) ↦ ec98938_7285_1_250 M ec98938_7285_1_8 (ec98938_7285_1_16 M) ec98938_7285_1_104 (ec98938_7285_1_368 M)

private theorem ec98938_7285_1_386 :
    ∀ (M : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec98938_7285_1_44 (ec98938_7285_1_208 M)) (ec98938_7285_1_16 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_44 ec98938_7285_1_8) :=
  fun (M : Nat) ↦ ec98938_7285_1_246 M ec98938_7285_1_8 (ec98938_7285_1_16 M) ec98938_7285_1_104 (ec98938_7285_1_368 M)

private theorem ec98938_7285_1_387 :
    ∀ (M : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7285_1_52 (ec98938_7285_1_207 M) ec98938_7285_1_1 ec98938_7285_1_103 :=
  fun (M : Nat) ↦ ec98938_7285_1_247 M ec98938_7285_1_1 (ec98938_7285_1_16 M) ec98938_7285_1_103 (ec98938_7285_1_369 M)

private theorem ec98938_7285_1_398 :
    ∀ (s M : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4100) ec98938_7285_1_28 (ec98938_7285_1_322 s M) ec98938_7285_1_11 (ec98938_7285_1_180 s M) :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 4100) ec98938_7285_1_28 (ec98938_7285_1_322 s M) ec98938_7285_1_11 (ec98938_7285_1_264 s M) (ec98938_7285_1_180 s M) (ec98938_7285_1_330 s M)

private theorem ec98938_7285_1_400 :
    ∀ (s M : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7285_1_52 (ec98938_7285_1_324 s M) ec98938_7285_1_18 (ec98938_7285_1_289 s M) :=
  fun (s M : Nat) ↦ ec98938_7285_1_336 s M ec98938_7285_1_18 (ec98938_7285_1_145 s M) (ec98938_7285_1_289 s M) (ec98938_7285_1_335 s M)

private theorem ec98938_7285_1_411 :
    ∀ (s M : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M) ec98938_7285_1_45 (ec98938_7285_1_323 s M) :=
  fun (s M : Nat) ↦ ec98938_7285_1_363 s M ec98938_7285_1_45 (ec98938_7285_1_149 s M) (ec98938_7285_1_323 s M) (ec98938_7285_1_359 s M)

private theorem ec98938_7285_1_416 :
    ∀ (s M : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec98938_7285_1_52 (ec98938_7285_1_324 s M) ec98938_7285_1_1 (ec98938_7285_1_225 s M) :=
  fun (s M : Nat) ↦ ec98938_7285_1_336 s M ec98938_7285_1_1 (ec98938_7285_1_119 M) (ec98938_7285_1_225 s M) (ec98938_7285_1_400 s M)

private theorem ec98938_7285_1_425 :
    ∀ (s M : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M) ec98938_7285_1_20 (ec98938_7285_1_288 s M) :=
  fun (s M : Nat) ↦ ec98938_7285_1_363 s M ec98938_7285_1_20 (ec98938_7285_1_145 s M) (ec98938_7285_1_288 s M) (ec98938_7285_1_411 s M)

private theorem ec98938_7285_1_438 :
    ∀ (s M : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M) ec98938_7285_1_3 (ec98938_7285_1_223 s M) :=
  fun (s M : Nat) ↦ ec98938_7285_1_363 s M ec98938_7285_1_3 (ec98938_7285_1_119 M) (ec98938_7285_1_223 s M) (ec98938_7285_1_425 s M)

private theorem ec98938_7285_1_440 :
    ∀ (s M : Nat) (R B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) d t :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_193 (ec98938_7285_1_437 s M R B)

private theorem ec98938_7285_1_441 :
    ∀ (s M : Nat) (R B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 d) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_192 (ec98938_7285_1_437 s M R B)

private theorem ec98938_7285_1_442 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_190 (ec98938_7285_1_437 s M R B)

private theorem ec98938_7285_1_443 :
    ∀ (s M : Nat) (R B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 d) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_194 (ec98938_7285_1_437 s M R B)

private theorem ec98938_7285_1_445 :
    ∀ (s M : Nat) (R B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add k l) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 (ec98938_7285_1_444 s M R B)

private theorem ec98938_7285_1_446 :
    ∀ (s M : Nat) (R B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (s M : Nat) (R B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 (ec98938_7285_1_444 s M R B)

private theorem ec98938_7285_1_447 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s M : Nat) (R B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 (ec98938_7285_1_444 s M R B)

private theorem ec98938_7285_1_448 :
    ∀ (s M : Nat) (R B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s M : Nat) (R B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 (ec98938_7285_1_444 s M R B)

private theorem ec98938_7285_1_449 :
    ∀ (s M : Nat) (R B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s M : Nat) (R B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 (ec98938_7285_1_444 s M R B)

private theorem ec98938_7285_1_450 :
    ∀ (s M : Nat) (R B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s M : Nat) (R B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_7285_1_444 s M R B)

private theorem ec98938_7285_1_451 :
    ∀ (s M : Nat) (R B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add k l) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 (ec98938_7285_1_444 s M R B)

private theorem ec98938_7285_1_452 :
    ∀ (s M : Nat) (R B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add k l) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 (ec98938_7285_1_444 s M R B)

private theorem ec98938_7285_1_453 :
    ∀ (s M : Nat) (R B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add k l) Bool.true :=
  fun (s M : Nat) (R B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 (ec98938_7285_1_444 s M R B)

private theorem ec98938_7285_1_454 :
    ∀ (s M : Nat) (R B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s M : Nat) (R B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_7285_1_444 s M R B)

private theorem ec98938_7285_1_455 :
    ∀ (s M : Nat) (R B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s M : Nat) (R B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 (ec98938_7285_1_444 s M R B)

private theorem ec98938_7285_1_457 :
    ∀ (s M : Nat) (R B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) d t :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_193 (ec98938_7285_1_439 s M R B)

private theorem ec98938_7285_1_459 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_190 (ec98938_7285_1_439 s M R B)

private theorem ec98938_7285_1_460 :
    ∀ (s M : Nat) (R B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 d) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_192 (ec98938_7285_1_439 s M R B)

private theorem ec98938_7285_1_461 :
    ∀ (s M : Nat) (R B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 d) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_194 (ec98938_7285_1_439 s M R B)

private theorem ec98938_7285_1_462 :
    ∀ (s M : Nat) (R B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (s M : Nat) (R B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 (ec98938_7285_1_458 s M R B)

private theorem ec98938_7285_1_463 :
    ∀ (s M : Nat) (R B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s M : Nat) (R B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_7285_1_458 s M R B)

private theorem ec98938_7285_1_464 :
    ∀ (s M : Nat) (R B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s M : Nat) (R B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 (ec98938_7285_1_458 s M R B)

private theorem ec98938_7285_1_465 :
    ∀ (s M : Nat) (R B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s M : Nat) (R B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 (ec98938_7285_1_458 s M R B)

private theorem ec98938_7285_1_466 :
    ∀ (s M : Nat) (R B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add k l) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 (ec98938_7285_1_458 s M R B)

private theorem ec98938_7285_1_467 :
    ∀ (s M : Nat) (R B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add k l) Bool.true :=
  fun (s M : Nat) (R B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 (ec98938_7285_1_458 s M R B)

private theorem ec98938_7285_1_468 :
    ∀ (s M : Nat) (R B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add k l) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 (ec98938_7285_1_458 s M R B)

private theorem ec98938_7285_1_469 :
    ∀ (s M : Nat) (R B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s M : Nat) (R B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 (ec98938_7285_1_458 s M R B)

private theorem ec98938_7285_1_470 :
    ∀ (s M : Nat) (R B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s M : Nat) (R B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_7285_1_458 s M R B)

private theorem ec98938_7285_1_471 :
    ∀ (s M : Nat) (R B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add k l) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 (ec98938_7285_1_458 s M R B)

private theorem ec98938_7285_1_472 :
    ∀ (s M : Nat) (R B y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (ec98938_7285_1_35 s) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_35 s) y) (Nat.add k l) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_464 s M R B (ec98938_7285_1_35 s)

private theorem ec98938_7285_1_474 :
    ∀ (s M : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M)) (ec98938_7285_1_202 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_69 (nat_lit 1)) :=
  fun (s M : Nat) ↦ ec98938_7285_1_361 s M (nat_lit 1) (ec98938_7285_1_202 s M) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec98938_7285_1_438 s M)

private theorem ec98938_7285_1_477 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_158 s) R) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ (ec98938_7285_1_168 s R).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 132) ec98938_7285_1_23 (ec98938_7285_1_201 s) (Nat.add ec98938_7285_1_98 ec98938_7285_1_129) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7285_1_158 s) (nat_lit 0) (ec98938_7285_1_32 ec98938_7285_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 (ec98938_7285_1_236 s)) (ec98938_7285_1_233 s ec98938_7285_1_2 (ec98938_7285_1_158 s) (ec98938_7285_1_74 s) (ec98938_7285_1_235 s)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_7285_1_236 s) ec98938_7285_1_98 ec98938_7285_1_129 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 (ec98938_7285_1_236 s) ec98938_7285_1_80 Bool.true (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 (ec98938_7285_1_236 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7285_1_13 s) (nat_lit 0) ec98938_7285_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 (ec98938_7285_1_236 s)) (ec98938_7285_1_232 s (nat_lit 1) (ec98938_7285_1_13 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 132)) (ec98938_7285_1_357 s)) (ec98938_7285_1_259 s hs))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 (ec98938_7285_1_236 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec98938_7285_1_13 s)) (ec98938_7285_1_158 s) ec98938_7285_1_73 ec98938_7285_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_7285_1_236 s) (ec98938_7285_1_13 s) ec98938_7285_1_40 (nat_lit 32) (ec98938_7285_1_233 s (nat_lit 1) (ec98938_7285_1_13 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 132)) (ec98938_7285_1_357 s))) (ec98938_7285_1_232 s ec98938_7285_1_2 (ec98938_7285_1_158 s) (ec98938_7285_1_74 s) (ec98938_7285_1_235 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 (ec98938_7285_1_158 s) (ec98938_7285_1_13 s) Bool.false (nat_lit 32) (nat_lit 0) (ec98938_7285_1_152 s))))) (ec98938_7285_1_307 M R hM hR)

private theorem ec98938_7285_1_478 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_158 s) R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_158 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true R)) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ (ec98938_7285_1_168 s R).2.2.2.2.2.2.2.2.2.2.1 (ec98938_7285_1_477 s M R hs hM hR)

private theorem ec98938_7285_1_479 :
    ∀ (M : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7285_1_119 M) :=
  fun (M : Nat) ↦ ec98938_7285_1_67 (ec98938_7285_1_207 M) (ec98938_7285_1_112 ec98938_7285_1_218) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7285_1_119 M) (nat_lit 0) ec98938_7285_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 (ec98938_7285_1_244 M)) (ec98938_7285_1_251 M ec98938_7285_1_18 (ec98938_7285_1_119 M) (ec98938_7285_1_140 M) (ec98938_7285_1_252 M)) (nat_lit 0) ((by decide +kernel)) (ec98938_7285_1_257 M ec98938_7285_1_108 ec98938_7285_1_218 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 (ec98938_7285_1_244 M) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7285_1_16 M) (nat_lit 0) ec98938_7285_1_92 (ec98938_7285_1_258 M) (ec98938_7285_1_254 M ec98938_7285_1_1 (ec98938_7285_1_16 M) ec98938_7285_1_103 (ec98938_7285_1_369 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 M).1) (ec98938_7285_1_257 M ec98938_7285_1_96 ec98938_7285_1_176 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 (ec98938_7285_1_244 M) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7285_1_55 (nat_lit 0) ec98938_7285_1_82 (ec98938_7285_1_258 M) (ec98938_7285_1_254 M (nat_lit 1) ec98938_7285_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec98938_7285_1_387 M)) ec98938_7285_1_261) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 (ec98938_7285_1_244 M) (ec98938_7285_1_105 M) (ec98938_7285_1_119 M) ec98938_7285_1_135 ec98938_7285_1_101 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 (ec98938_7285_1_244 M) (ec98938_7285_1_16 M) ec98938_7285_1_55 ec98938_7285_1_94 ec98938_7285_1_70 (ec98938_7285_1_251 M ec98938_7285_1_1 (ec98938_7285_1_16 M) ec98938_7285_1_103 (ec98938_7285_1_369 M)) (ec98938_7285_1_251 M (nat_lit 1) ec98938_7285_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec98938_7285_1_387 M))) (ec98938_7285_1_254 M ec98938_7285_1_18 (ec98938_7285_1_119 M) (ec98938_7285_1_140 M) (ec98938_7285_1_252 M)) (ec98938_7285_1_50 M))))

private theorem ec98938_7285_1_480 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) ec98938_7285_1_181 (ec98938_7285_1_435 s M R B) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_440 s M R B ec98938_7285_1_181 ec98938_7285_1_15 (ec98938_7285_1_435 s M R B) (ec98938_7285_1_442 s M R B)

private theorem ec98938_7285_1_481 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) ec98938_7285_1_181 (ec98938_7285_1_436 s M R B) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_457 s M R B ec98938_7285_1_181 ec98938_7285_1_15 (ec98938_7285_1_436 s M R B) (ec98938_7285_1_459 s M R B)

private theorem ec98938_7285_1_482 :
    ∀ (s M : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7285_1_264 s M) :=
  fun (s M : Nat) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 4100) ec98938_7285_1_28 (ec98938_7285_1_322 s M) (Nat.add ec98938_7285_1_99 ec98938_7285_1_126) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7285_1_264 s M) (nat_lit 0) (ec98938_7285_1_33 ec98938_7285_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 (ec98938_7285_1_332 s M)) (ec98938_7285_1_331 s M ec98938_7285_1_11 (ec98938_7285_1_264 s M) (ec98938_7285_1_180 s M) (ec98938_7285_1_330 s M)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_7285_1_332 s M) ec98938_7285_1_99 ec98938_7285_1_126 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 (ec98938_7285_1_332 s M) ec98938_7285_1_75 Bool.true (nat_lit 1023) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 (ec98938_7285_1_332 s M) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7285_1_163 s M) (nat_lit 0) ec98938_7285_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 (ec98938_7285_1_332 s M)) (ec98938_7285_1_328 s M (nat_lit 1) (ec98938_7285_1_163 s M) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4100)) (ec98938_7285_1_398 s M)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true (ec98938_7285_1_16 M) (ec98938_7285_1_131 s)).1 (ec98938_7285_1_302 M hM) (ec98938_7285_1_290 s hs)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 (ec98938_7285_1_332 s M) (ec98938_7285_1_171 s M) (ec98938_7285_1_264 s M) ec98938_7285_1_78 ec98938_7285_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_7285_1_332 s M) (ec98938_7285_1_163 s M) ec98938_7285_1_39 (nat_lit 1024) (ec98938_7285_1_331 s M (nat_lit 1) (ec98938_7285_1_163 s M) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4100)) (ec98938_7285_1_398 s M))) (ec98938_7285_1_328 s M ec98938_7285_1_11 (ec98938_7285_1_264 s M) (ec98938_7285_1_180 s M) (ec98938_7285_1_330 s M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_s845 (ec98938_7285_1_16 M) (ec98938_7285_1_216 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1024) (ec98938_7285_1_131 s)) (ec98938_7285_1_264 s M) (ec98938_7285_1_171 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_s845 (ec98938_7285_1_86 M (ec98938_7285_1_216 s)) (ec98938_7285_1_264 s M) (ec98938_7285_1_292 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 (ec98938_7285_1_16 M) (ec98938_7285_1_216 s) (ec98938_7285_1_121 M) (ec98938_7285_1_267 s) (ec98938_7285_1_292 s M) (ec98938_7285_1_21 M) (ec98938_7285_1_220 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_s845 (ec98938_7285_1_16 M) ec98938_7285_1_38 (ec98938_7285_1_267 s) (ec98938_7285_1_267 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_s845 (ec98938_7285_1_267 s)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 (ec98938_7285_1_216 s) (ec98938_7285_1_16 M) (ec98938_7285_1_267 s) (ec98938_7285_1_121 M) (ec98938_7285_1_292 s M) (ec98938_7285_1_220 s) (ec98938_7285_1_21 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_s845 (ec98938_7285_1_16 M) (ec98938_7285_1_267 s) ec98938_7285_1_38 (ec98938_7285_1_267 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_s845 (ec98938_7285_1_267 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale_s845 (ec98938_7285_1_16 M) (nat_lit 1024) (ec98938_7285_1_131 s) (ec98938_7285_1_163 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec98938_7285_1_163 s M))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 (ec98938_7285_1_216 s) (ec98938_7285_1_131 s) Bool.false (nat_lit 1024) (nat_lit 0) (ec98938_7285_1_214 s)))))

private theorem ec98938_7285_1_483 :
    ∀ (s M : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_216 s) (ec98938_7285_1_16 M))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_216 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_16 M))) :=
  fun (s M : Nat) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true (ec98938_7285_1_216 s) (ec98938_7285_1_16 M)).2.2.2.2.2.2.2.2.2.2.1 (ec98938_7285_1_482 s M hs hM)

private theorem ec98938_7285_1_484 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_264 s M) R) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ (ec98938_7285_1_271 s M R).1 (ec98938_7285_1_482 s M hs hM) (ec98938_7285_1_307 M R hM hR)

private theorem ec98938_7285_1_485 :
    ∀ (M : Nat), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec98938_7285_1_119 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec98938_7285_1_16 M)) :=
  fun (M : Nat) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) ↦ ec98938_7285_1_31 (ec98938_7285_1_119 M) (ec98938_7285_1_16 M) (ec98938_7285_1_479 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 16) ec98938_7285_1_44 (ec98938_7285_1_208 M) (Nat.add ec98938_7285_1_173 ec98938_7285_1_136) (ec98938_7285_1_119 M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec98938_7285_1_16 M)) (ec98938_7285_1_58 ec98938_7285_1_24) (Nat.mul (nat_lit 2) ec98938_7285_1_89) (ec98938_7285_1_246 M ec98938_7285_1_24 (ec98938_7285_1_119 M) (ec98938_7285_1_139 M) (ec98938_7285_1_245 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_7285_1_249 M) (ec98938_7285_1_16 M) ec98938_7285_1_89 (nat_lit 2) (ec98938_7285_1_248 M ec98938_7285_1_8 (ec98938_7285_1_16 M) ec98938_7285_1_104 (ec98938_7285_1_368 M))) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_7285_1_249 M) ec98938_7285_1_173 ec98938_7285_1_136 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 (ec98938_7285_1_249 M) (ec98938_7285_1_119 M) (ec98938_7285_1_105 M) ec98938_7285_1_111 ec98938_7285_1_132 (ec98938_7285_1_248 M ec98938_7285_1_24 (ec98938_7285_1_119 M) (ec98938_7285_1_139 M) (ec98938_7285_1_245 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 (ec98938_7285_1_249 M) (ec98938_7285_1_16 M) ec98938_7285_1_55 ec98938_7285_1_93 ec98938_7285_1_81 (ec98938_7285_1_386 M) (ec98938_7285_1_246 M (nat_lit 1) ec98938_7285_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec98938_7285_1_385 M))) (ec98938_7285_1_50 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 (ec98938_7285_1_249 M) ec98938_7285_1_55 (ec98938_7285_1_16 M) ec98938_7285_1_83 ec98938_7285_1_93 (ec98938_7285_1_248 M (nat_lit 1) ec98938_7285_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec98938_7285_1_385 M)) (ec98938_7285_1_386 M) (ec98938_7285_1_56 M hM))))

private theorem ec98938_7285_1_486 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) ec98938_7285_1_172 (ec98938_7285_1_432 s M R B) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_440 s M R B ec98938_7285_1_172 (ec98938_7285_1_144 s) (ec98938_7285_1_432 s M R B) (ec98938_7285_1_480 s M R B)

private theorem ec98938_7285_1_487 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_264 s M) R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_264 s M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true R)) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ (ec98938_7285_1_271 s M R).2.2.2.2.2.2.2.2.2.2.1 (ec98938_7285_1_484 s M R hs hM hR)

private theorem ec98938_7285_1_488 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1024) (@instOfNatAtLeastTwo Real (nat_lit 1024) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1023) (instOfNatNat (nat_lit 1023))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1022) (instOfNatNat (nat_lit 1022))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@Nat.cast Real Real.instNatCast M)) R) B → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_279 s M R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) (hB : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1024) (@instOfNatAtLeastTwo Real (nat_lit 1024) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1023) (instOfNatNat (nat_lit 1023))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1022) (instOfNatNat (nat_lit 1022))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@Nat.cast Real Real.instNatCast M)) R) B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.true (ec98938_7285_1_279 s M R) B hB (ec98938_7285_1_484 s M R hs hM hR)

private theorem ec98938_7285_1_489 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) ec98938_7285_1_172 (ec98938_7285_1_433 s M R B) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_457 s M R B ec98938_7285_1_172 (ec98938_7285_1_144 s) (ec98938_7285_1_433 s M R B) (ec98938_7285_1_481 s M R B)

private theorem ec98938_7285_1_490 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) ec98938_7285_1_165 (ec98938_7285_1_429 s M R B) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_440 s M R B ec98938_7285_1_165 (ec98938_7285_1_161 s) (ec98938_7285_1_429 s M R B) (ec98938_7285_1_486 s M R B)

private theorem ec98938_7285_1_491 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) ec98938_7285_1_165 (ec98938_7285_1_430 s M R B) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_457 s M R B ec98938_7285_1_165 (ec98938_7285_1_161 s) (ec98938_7285_1_430 s M R B) (ec98938_7285_1_489 s M R B)

private theorem ec98938_7285_1_492 :
    ∀ (s M : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7285_1_202 s M) :=
  fun (s M : Nat) ↦ ec98938_7285_1_67 (ec98938_7285_1_324 s M) (ec98938_7285_1_112 ec98938_7285_1_230) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7285_1_202 s M) (nat_lit 0) ec98938_7285_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 (ec98938_7285_1_337 s M)) (ec98938_7285_1_333 s M (nat_lit 1) (ec98938_7285_1_202 s M) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec98938_7285_1_416 s M)) (nat_lit 0) ((by decide +kernel)) (ec98938_7285_1_338 s M ec98938_7285_1_108 ec98938_7285_1_230 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 (ec98938_7285_1_337 s M) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7285_1_119 M) (nat_lit 0) ec98938_7285_1_92 (ec98938_7285_1_339 s M) (ec98938_7285_1_334 s M ec98938_7285_1_1 (ec98938_7285_1_119 M) (ec98938_7285_1_225 s M) (ec98938_7285_1_400 s M)) (ec98938_7285_1_479 M)) (ec98938_7285_1_338 s M ec98938_7285_1_116 ec98938_7285_1_175 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 (ec98938_7285_1_337 s M) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7285_1_145 s M) (nat_lit 0) ec98938_7285_1_101 (ec98938_7285_1_339 s M) (ec98938_7285_1_334 s M ec98938_7285_1_18 (ec98938_7285_1_145 s M) (ec98938_7285_1_289 s M) (ec98938_7285_1_335 s M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 (ec98938_7285_1_133 s M)).1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 (ec98938_7285_1_337 s M) (ec98938_7285_1_188 s M) (ec98938_7285_1_202 s M) ec98938_7285_1_147 ec98938_7285_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 (ec98938_7285_1_337 s M) (ec98938_7285_1_119 M) (ec98938_7285_1_145 s M) ec98938_7285_1_94 ec98938_7285_1_102 (ec98938_7285_1_333 s M ec98938_7285_1_1 (ec98938_7285_1_119 M) (ec98938_7285_1_225 s M) (ec98938_7285_1_400 s M)) (ec98938_7285_1_333 s M ec98938_7285_1_18 (ec98938_7285_1_145 s M) (ec98938_7285_1_289 s M) (ec98938_7285_1_335 s M))) (ec98938_7285_1_334 s M (nat_lit 1) (ec98938_7285_1_202 s M) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec98938_7285_1_416 s M)) (ec98938_7285_1_174 s M))))

private theorem ec98938_7285_1_493 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) ec98938_7285_1_160 (ec98938_7285_1_426 s M R B) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_440 s M R B ec98938_7285_1_160 (ec98938_7285_1_36 M) (ec98938_7285_1_426 s M R B) (ec98938_7285_1_490 s M R B)

private theorem ec98938_7285_1_494 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) ec98938_7285_1_160 (ec98938_7285_1_428 s M R B) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_457 s M R B ec98938_7285_1_160 (ec98938_7285_1_36 M) (ec98938_7285_1_428 s M R B) (ec98938_7285_1_491 s M R B)

private theorem ec98938_7285_1_495 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec98938_7285_1_202 s M) (ec98938_7285_1_182 s R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_202 s M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_182 s R))) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) ↦ (ec98938_7285_1_305 s M R).2.2.2.2.2.2.2.2.2.2.1 ((ec98938_7285_1_305 s M R).1 (ec98938_7285_1_492 s M) (ec98938_7285_1_477 s M R hs hM hR))

private theorem ec98938_7285_1_496 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) ec98938_7285_1_154 (ec98938_7285_1_421 s M R B) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_440 s M R B ec98938_7285_1_154 (ec98938_7285_1_221 s) (ec98938_7285_1_421 s M R B) (ec98938_7285_1_493 s M R B)

private theorem ec98938_7285_1_497 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) ec98938_7285_1_154 (ec98938_7285_1_423 s M R B) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_457 s M R B ec98938_7285_1_154 (ec98938_7285_1_221 s) (ec98938_7285_1_423 s M R B) (ec98938_7285_1_494 s M R B)

private theorem ec98938_7285_1_498 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_36 M)) ec98938_7285_1_293 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_221 s) (ec98938_7285_1_36 M))) (Nat.add ec98938_7285_1_287 ec98938_7285_1_293) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_446 s M R B (ec98938_7285_1_221 s) (ec98938_7285_1_36 M) ec98938_7285_1_287 ec98938_7285_1_293 (ec98938_7285_1_441 s M R B ec98938_7285_1_154 (ec98938_7285_1_221 s) (ec98938_7285_1_421 s M R B) (ec98938_7285_1_493 s M R B))

private theorem ec98938_7285_1_499 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_36 M)) ec98938_7285_1_293 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_221 s) (ec98938_7285_1_36 M))) (Nat.add ec98938_7285_1_287 ec98938_7285_1_293) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_462 s M R B (ec98938_7285_1_221 s) (ec98938_7285_1_36 M) ec98938_7285_1_287 ec98938_7285_1_293 (ec98938_7285_1_460 s M R B ec98938_7285_1_154 (ec98938_7285_1_221 s) (ec98938_7285_1_423 s M R B) (ec98938_7285_1_494 s M R B))

private theorem ec98938_7285_1_500 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) ec98938_7285_1_150 (ec98938_7285_1_419 s M R) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_440 s M R B ec98938_7285_1_150 (ec98938_7285_1_12 B) (ec98938_7285_1_419 s M R) (ec98938_7285_1_496 s M R B)

private theorem ec98938_7285_1_501 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (ec98938_7285_1_12 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_150) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_443 s M R B ec98938_7285_1_150 (ec98938_7285_1_12 B) (ec98938_7285_1_419 s M R) (ec98938_7285_1_496 s M R B)

private theorem ec98938_7285_1_502 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_12 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_150) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_441 s M R B ec98938_7285_1_150 (ec98938_7285_1_12 B) (ec98938_7285_1_419 s M R) (ec98938_7285_1_496 s M R B)

private theorem ec98938_7285_1_503 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_12 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_150) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_460 s M R B ec98938_7285_1_150 (ec98938_7285_1_12 B) (ec98938_7285_1_420 s M R) (ec98938_7285_1_497 s M R B)

private theorem ec98938_7285_1_504 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (ec98938_7285_1_12 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_150) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_461 s M R B ec98938_7285_1_150 (ec98938_7285_1_12 B) (ec98938_7285_1_420 s M R) (ec98938_7285_1_497 s M R B)

private theorem ec98938_7285_1_505 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) ec98938_7285_1_150 (ec98938_7285_1_420 s M R) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_457 s M R B ec98938_7285_1_150 (ec98938_7285_1_12 B) (ec98938_7285_1_420 s M R) (ec98938_7285_1_497 s M R B)

private theorem ec98938_7285_1_506 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (ec98938_7285_1_313 s M R) ec98938_7285_1_272 → @LT.lt Real Real.instLT (ec98938_7285_1_12 B) (ec98938_7285_1_313 s M R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_283 ec98938_7285_1_272) Bool.true :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_453 s M R B (ec98938_7285_1_12 B) (ec98938_7285_1_313 s M R) ec98938_7285_1_283 ec98938_7285_1_272 (ec98938_7285_1_502 s M R B)

private theorem ec98938_7285_1_507 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (ec98938_7285_1_313 s M R) ec98938_7285_1_272 → @LT.lt Real Real.instLT (ec98938_7285_1_12 B) (ec98938_7285_1_313 s M R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_283 ec98938_7285_1_272) Bool.true :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_467 s M R B (ec98938_7285_1_12 B) (ec98938_7285_1_313 s M R) ec98938_7285_1_283 ec98938_7285_1_272 (ec98938_7285_1_503 s M R B)

private theorem ec98938_7285_1_508 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) ec98938_7285_1_148 (ec98938_7285_1_417 s M R) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_440 s M R B ec98938_7285_1_148 (ec98938_7285_1_185 s R) (ec98938_7285_1_417 s M R) (ec98938_7285_1_500 s M R B)

private theorem ec98938_7285_1_509 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (ec98938_7285_1_185 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_148) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_443 s M R B ec98938_7285_1_148 (ec98938_7285_1_185 s R) (ec98938_7285_1_417 s M R) (ec98938_7285_1_500 s M R B)

private theorem ec98938_7285_1_510 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_185 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_148) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_441 s M R B ec98938_7285_1_148 (ec98938_7285_1_185 s R) (ec98938_7285_1_417 s M R) (ec98938_7285_1_500 s M R B)

private theorem ec98938_7285_1_511 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (ec98938_7285_1_185 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_148) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_461 s M R B ec98938_7285_1_148 (ec98938_7285_1_185 s R) (ec98938_7285_1_418 s M R) (ec98938_7285_1_505 s M R B)

private theorem ec98938_7285_1_512 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) ec98938_7285_1_148 (ec98938_7285_1_418 s M R) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_457 s M R B ec98938_7285_1_148 (ec98938_7285_1_185 s R) (ec98938_7285_1_418 s M R) (ec98938_7285_1_505 s M R B)

private theorem ec98938_7285_1_513 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_185 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_148) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_460 s M R B ec98938_7285_1_148 (ec98938_7285_1_185 s R) (ec98938_7285_1_418 s M R) (ec98938_7285_1_505 s M R B)

private theorem ec98938_7285_1_514 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (ec98938_7285_1_177 s R) ec98938_7285_1_353 → @Eq Real (ec98938_7285_1_185 s R) (ec98938_7285_1_177 s R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_276 ec98938_7285_1_353) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_445 s M R B (ec98938_7285_1_185 s R) (ec98938_7285_1_177 s R) ec98938_7285_1_276 ec98938_7285_1_353 (ec98938_7285_1_510 s M R B)

private theorem ec98938_7285_1_515 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (ec98938_7285_1_213 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_143) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_443 s M R B ec98938_7285_1_143 (ec98938_7285_1_213 s M) (ec98938_7285_1_412 s M R) (ec98938_7285_1_508 s M R B)

private theorem ec98938_7285_1_516 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) ec98938_7285_1_143 (ec98938_7285_1_412 s M R) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_440 s M R B ec98938_7285_1_143 (ec98938_7285_1_213 s M) (ec98938_7285_1_412 s M R) (ec98938_7285_1_508 s M R B)

private theorem ec98938_7285_1_517 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_213 s M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_143) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_441 s M R B ec98938_7285_1_143 (ec98938_7285_1_213 s M) (ec98938_7285_1_412 s M R) (ec98938_7285_1_508 s M R B)

private theorem ec98938_7285_1_518 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (ec98938_7285_1_177 s R) ec98938_7285_1_353 → @Eq Real (ec98938_7285_1_185 s R) (ec98938_7285_1_177 s R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_276 ec98938_7285_1_353) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_468 s M R B (ec98938_7285_1_185 s R) (ec98938_7285_1_177 s R) ec98938_7285_1_276 ec98938_7285_1_353 (ec98938_7285_1_513 s M R B)

private theorem ec98938_7285_1_519 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) ec98938_7285_1_143 (ec98938_7285_1_414 s M R) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_457 s M R B ec98938_7285_1_143 (ec98938_7285_1_213 s M) (ec98938_7285_1_414 s M R) (ec98938_7285_1_512 s M R B)

private theorem ec98938_7285_1_520 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (ec98938_7285_1_213 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_143) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_461 s M R B ec98938_7285_1_143 (ec98938_7285_1_213 s M) (ec98938_7285_1_414 s M R) (ec98938_7285_1_512 s M R B)

private theorem ec98938_7285_1_521 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_213 s M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_143) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_460 s M R B ec98938_7285_1_143 (ec98938_7285_1_213 s M) (ec98938_7285_1_414 s M R) (ec98938_7285_1_512 s M R B)

private theorem ec98938_7285_1_522 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (ec98938_7285_1_185 s R) ec98938_7285_1_278 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_213 s M) (ec98938_7285_1_185 s R)) (Nat.add ec98938_7285_1_274 ec98938_7285_1_278) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_449 s M R B (ec98938_7285_1_213 s M) (ec98938_7285_1_185 s R) ec98938_7285_1_274 ec98938_7285_1_278 (ec98938_7285_1_515 s M R B)

private theorem ec98938_7285_1_523 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_124 M) ec98938_7285_1_142) ec98938_7285_1_329 → @LE.le Real Real.instLE (ec98938_7285_1_213 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_124 M) ec98938_7285_1_142) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_273 ec98938_7285_1_329) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_451 s M R B (ec98938_7285_1_213 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_124 M) ec98938_7285_1_142) ec98938_7285_1_273 ec98938_7285_1_329 (ec98938_7285_1_517 s M R B)

private theorem ec98938_7285_1_524 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (ec98938_7285_1_313 s M R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_137) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_443 s M R B ec98938_7285_1_137 (ec98938_7285_1_313 s M R) (ec98938_7285_1_401 s M R) (ec98938_7285_1_516 s M R B)

private theorem ec98938_7285_1_525 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_313 s M R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_137) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_441 s M R B ec98938_7285_1_137 (ec98938_7285_1_313 s M R) (ec98938_7285_1_401 s M R) (ec98938_7285_1_516 s M R B)

private theorem ec98938_7285_1_526 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) ec98938_7285_1_137 (ec98938_7285_1_401 s M R) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_440 s M R B ec98938_7285_1_137 (ec98938_7285_1_313 s M R) (ec98938_7285_1_401 s M R) (ec98938_7285_1_516 s M R B)

private theorem ec98938_7285_1_527 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (ec98938_7285_1_185 s R) ec98938_7285_1_278 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_213 s M) (ec98938_7285_1_185 s R)) (Nat.add ec98938_7285_1_274 ec98938_7285_1_278) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_464 s M R B (ec98938_7285_1_213 s M) (ec98938_7285_1_185 s R) ec98938_7285_1_274 ec98938_7285_1_278 (ec98938_7285_1_520 s M R B)

private theorem ec98938_7285_1_528 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (ec98938_7285_1_313 s M R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_137) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_461 s M R B ec98938_7285_1_137 (ec98938_7285_1_313 s M R) (ec98938_7285_1_403 s M R) (ec98938_7285_1_519 s M R B)

private theorem ec98938_7285_1_529 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_313 s M R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_137) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_460 s M R B ec98938_7285_1_137 (ec98938_7285_1_313 s M R) (ec98938_7285_1_403 s M R) (ec98938_7285_1_519 s M R B)

private theorem ec98938_7285_1_530 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) ec98938_7285_1_137 (ec98938_7285_1_403 s M R) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_457 s M R B ec98938_7285_1_137 (ec98938_7285_1_313 s M R) (ec98938_7285_1_403 s M R) (ec98938_7285_1_519 s M R B)

private theorem ec98938_7285_1_531 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) ec98938_7285_1_128 (ec98938_7285_1_396 s M R) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_440 s M R B ec98938_7285_1_128 (ec98938_7285_1_7 R) (ec98938_7285_1_396 s M R) (ec98938_7285_1_526 s M R B)

private theorem ec98938_7285_1_532 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (ec98938_7285_1_7 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_128) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_443 s M R B ec98938_7285_1_128 (ec98938_7285_1_7 R) (ec98938_7285_1_396 s M R) (ec98938_7285_1_526 s M R B)

private theorem ec98938_7285_1_533 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_7 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_128) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_441 s M R B ec98938_7285_1_128 (ec98938_7285_1_7 R) (ec98938_7285_1_396 s M R) (ec98938_7285_1_526 s M R B)

private theorem ec98938_7285_1_534 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (ec98938_7285_1_309 s M R) ec98938_7285_1_349 → @Eq Real (ec98938_7285_1_313 s M R) (ec98938_7285_1_309 s M R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_270 ec98938_7285_1_349) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_445 s M R B (ec98938_7285_1_313 s M R) (ec98938_7285_1_309 s M R) ec98938_7285_1_270 ec98938_7285_1_349 (ec98938_7285_1_525 s M R B)

private theorem ec98938_7285_1_535 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (ec98938_7285_1_7 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_128) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_461 s M R B ec98938_7285_1_128 (ec98938_7285_1_7 R) (ec98938_7285_1_399 s M R) (ec98938_7285_1_530 s M R B)

private theorem ec98938_7285_1_536 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) ec98938_7285_1_128 (ec98938_7285_1_399 s M R) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_457 s M R B ec98938_7285_1_128 (ec98938_7285_1_7 R) (ec98938_7285_1_399 s M R) (ec98938_7285_1_530 s M R B)

private theorem ec98938_7285_1_537 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_7 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_128) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_460 s M R B ec98938_7285_1_128 (ec98938_7285_1_7 R) (ec98938_7285_1_399 s M R) (ec98938_7285_1_530 s M R B)

private theorem ec98938_7285_1_538 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (ec98938_7285_1_309 s M R) ec98938_7285_1_349 → @Eq Real (ec98938_7285_1_313 s M R) (ec98938_7285_1_309 s M R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_270 ec98938_7285_1_349) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_468 s M R B (ec98938_7285_1_313 s M R) (ec98938_7285_1_309 s M R) ec98938_7285_1_270 ec98938_7285_1_349 (ec98938_7285_1_529 s M R B)

private theorem ec98938_7285_1_539 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_268 s M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_120) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_441 s M R B ec98938_7285_1_120 (ec98938_7285_1_268 s M) (ec98938_7285_1_381 s M R) (ec98938_7285_1_531 s M R B)

private theorem ec98938_7285_1_540 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (ec98938_7285_1_268 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_120) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_443 s M R B ec98938_7285_1_120 (ec98938_7285_1_268 s M) (ec98938_7285_1_381 s M R) (ec98938_7285_1_531 s M R B)

private theorem ec98938_7285_1_541 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) ec98938_7285_1_120 (ec98938_7285_1_381 s M R) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_440 s M R B ec98938_7285_1_120 (ec98938_7285_1_268 s M) (ec98938_7285_1_381 s M R) (ec98938_7285_1_531 s M R B)

private theorem ec98938_7285_1_542 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) ec98938_7285_1_120 (ec98938_7285_1_390 s M R) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_457 s M R B ec98938_7285_1_120 (ec98938_7285_1_268 s M) (ec98938_7285_1_390 s M R) (ec98938_7285_1_536 s M R B)

private theorem ec98938_7285_1_543 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_268 s M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_120) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_460 s M R B ec98938_7285_1_120 (ec98938_7285_1_268 s M) (ec98938_7285_1_390 s M R) (ec98938_7285_1_536 s M R B)

private theorem ec98938_7285_1_544 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (ec98938_7285_1_268 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_120) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_461 s M R B ec98938_7285_1_120 (ec98938_7285_1_268 s M) (ec98938_7285_1_390 s M R) (ec98938_7285_1_536 s M R B)

private theorem ec98938_7285_1_545 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_221 s) (ec98938_7285_1_36 M))) (Nat.add ec98938_7285_1_287 ec98938_7285_1_293) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_498 s M R B (ec98938_7285_1_441 s M R B ec98938_7285_1_160 (ec98938_7285_1_36 M) (ec98938_7285_1_426 s M R B) (ec98938_7285_1_490 s M R B))

private theorem ec98938_7285_1_546 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_7 R)) ec98938_7285_1_266 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_268 s M) (ec98938_7285_1_7 R))) (Nat.add ec98938_7285_1_262 ec98938_7285_1_266) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_446 s M R B (ec98938_7285_1_268 s M) (ec98938_7285_1_7 R) ec98938_7285_1_262 ec98938_7285_1_266 (ec98938_7285_1_539 s M R B)

private theorem ec98938_7285_1_547 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (ec98938_7285_1_285 s M R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_115) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_443 s M R B ec98938_7285_1_115 (ec98938_7285_1_285 s M R) (ec98938_7285_1_352 s M) (ec98938_7285_1_541 s M R B)

private theorem ec98938_7285_1_548 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) ec98938_7285_1_115 (ec98938_7285_1_352 s M) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_440 s M R B ec98938_7285_1_115 (ec98938_7285_1_285 s M R) (ec98938_7285_1_352 s M) (ec98938_7285_1_541 s M R B)

private theorem ec98938_7285_1_549 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_285 s M R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_115) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_441 s M R B ec98938_7285_1_115 (ec98938_7285_1_285 s M R) (ec98938_7285_1_352 s M) (ec98938_7285_1_541 s M R B)

private theorem ec98938_7285_1_550 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_221 s) (ec98938_7285_1_36 M))) (Nat.add ec98938_7285_1_287 ec98938_7285_1_293) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_499 s M R B (ec98938_7285_1_460 s M R B ec98938_7285_1_160 (ec98938_7285_1_36 M) (ec98938_7285_1_428 s M R B) (ec98938_7285_1_491 s M R B))

private theorem ec98938_7285_1_551 :
    ∀ (s M : Nat) (R B : Real), @Eq Real (ec98938_7285_1_221 s) (ec98938_7285_1_151 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_370 ec98938_7285_1_286) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_452 s M R B (ec98938_7285_1_151 s) (ec98938_7285_1_221 s) ec98938_7285_1_370 ec98938_7285_1_286 (ec98938_7285_1_446 s M R B (ec98938_7285_1_144 s) ec98938_7285_1_15 ec98938_7285_1_298 ec98938_7285_1_300 (ec98938_7285_1_441 s M R B ec98938_7285_1_172 (ec98938_7285_1_144 s) (ec98938_7285_1_432 s M R B) (ec98938_7285_1_480 s M R B)) (ec98938_7285_1_441 s M R B ec98938_7285_1_181 ec98938_7285_1_15 (ec98938_7285_1_435 s M R B) (ec98938_7285_1_442 s M R B))) (ec98938_7285_1_443 s M R B ec98938_7285_1_154 (ec98938_7285_1_221 s) (ec98938_7285_1_421 s M R B) (ec98938_7285_1_493 s M R B))

private theorem ec98938_7285_1_552 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_370 ec98938_7285_1_286) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (B : Real) ↦ ec98938_7285_1_551 s M R B (ec98938_7285_1_378 s hs)

private theorem ec98938_7285_1_553 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_7 R)) ec98938_7285_1_266 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_268 s M) (ec98938_7285_1_7 R))) (Nat.add ec98938_7285_1_262 ec98938_7285_1_266) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_462 s M R B (ec98938_7285_1_268 s M) (ec98938_7285_1_7 R) ec98938_7285_1_262 ec98938_7285_1_266 (ec98938_7285_1_543 s M R B)

private theorem ec98938_7285_1_554 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) ec98938_7285_1_115 (ec98938_7285_1_371 s M) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_457 s M R B ec98938_7285_1_115 (ec98938_7285_1_285 s M R) (ec98938_7285_1_371 s M) (ec98938_7285_1_542 s M R B)

private theorem ec98938_7285_1_555 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_285 s M R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_115) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_460 s M R B ec98938_7285_1_115 (ec98938_7285_1_285 s M R) (ec98938_7285_1_371 s M) (ec98938_7285_1_542 s M R B)

private theorem ec98938_7285_1_556 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (ec98938_7285_1_285 s M R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_115) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_461 s M R B ec98938_7285_1_115 (ec98938_7285_1_285 s M R) (ec98938_7285_1_371 s M) (ec98938_7285_1_542 s M R B)

private theorem ec98938_7285_1_557 :
    ∀ (s M : Nat) (R B : Real), @Eq Real (ec98938_7285_1_221 s) (ec98938_7285_1_151 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_370 ec98938_7285_1_286) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_471 s M R B (ec98938_7285_1_151 s) (ec98938_7285_1_221 s) ec98938_7285_1_370 ec98938_7285_1_286 (ec98938_7285_1_462 s M R B (ec98938_7285_1_144 s) ec98938_7285_1_15 ec98938_7285_1_298 ec98938_7285_1_300 (ec98938_7285_1_460 s M R B ec98938_7285_1_172 (ec98938_7285_1_144 s) (ec98938_7285_1_433 s M R B) (ec98938_7285_1_481 s M R B)) (ec98938_7285_1_460 s M R B ec98938_7285_1_181 ec98938_7285_1_15 (ec98938_7285_1_436 s M R B) (ec98938_7285_1_459 s M R B))) (ec98938_7285_1_461 s M R B ec98938_7285_1_154 (ec98938_7285_1_221 s) (ec98938_7285_1_423 s M R B) (ec98938_7285_1_494 s M R B))

private theorem ec98938_7285_1_558 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_370 ec98938_7285_1_286) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (B : Real) ↦ ec98938_7285_1_557 s M R B (ec98938_7285_1_378 s hs)

private theorem ec98938_7285_1_559 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (ec98938_7285_1_268 s M) ec98938_7285_1_263 → @Eq Real (ec98938_7285_1_268 s M) (ec98938_7285_1_260 s M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_355 ec98938_7285_1_263) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_452 s M R B (ec98938_7285_1_260 s M) (ec98938_7285_1_268 s M) ec98938_7285_1_355 ec98938_7285_1_263 (ec98938_7285_1_545 s M R B)

private theorem ec98938_7285_1_560 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) ec98938_7285_1_109 (ec98938_7285_1_320 s) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_440 s M R B ec98938_7285_1_109 (ec98938_7285_1_124 M) (ec98938_7285_1_320 s) (ec98938_7285_1_548 s M R B)

private theorem ec98938_7285_1_561 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (ec98938_7285_1_124 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_109) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_443 s M R B ec98938_7285_1_109 (ec98938_7285_1_124 M) (ec98938_7285_1_320 s) (ec98938_7285_1_548 s M R B)

private theorem ec98938_7285_1_562 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_124 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_109) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_441 s M R B ec98938_7285_1_109 (ec98938_7285_1_124 M) (ec98938_7285_1_320 s) (ec98938_7285_1_548 s M R B)

private theorem ec98938_7285_1_563 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (ec98938_7285_1_12 B) ec98938_7285_1_282 → @LE.le Real Real.instLE (ec98938_7285_1_285 s M R) (ec98938_7285_1_12 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_256 ec98938_7285_1_282) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_451 s M R B (ec98938_7285_1_285 s M R) (ec98938_7285_1_12 B) ec98938_7285_1_256 ec98938_7285_1_282 (ec98938_7285_1_549 s M R B)

private theorem ec98938_7285_1_564 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (ec98938_7285_1_268 s M) ec98938_7285_1_263 → @Eq Real (ec98938_7285_1_268 s M) (ec98938_7285_1_260 s M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_355 ec98938_7285_1_263) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_471 s M R B (ec98938_7285_1_260 s M) (ec98938_7285_1_268 s M) ec98938_7285_1_355 ec98938_7285_1_263 (ec98938_7285_1_550 s M R B)

private theorem ec98938_7285_1_565 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (ec98938_7285_1_124 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_109) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_461 s M R B ec98938_7285_1_109 (ec98938_7285_1_124 M) (ec98938_7285_1_342 s M) (ec98938_7285_1_554 s M R B)

private theorem ec98938_7285_1_566 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_124 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_109) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_460 s M R B ec98938_7285_1_109 (ec98938_7285_1_124 M) (ec98938_7285_1_342 s M) (ec98938_7285_1_554 s M R B)

private theorem ec98938_7285_1_567 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) ec98938_7285_1_109 (ec98938_7285_1_342 s M) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_457 s M R B ec98938_7285_1_109 (ec98938_7285_1_124 M) (ec98938_7285_1_342 s M) (ec98938_7285_1_554 s M R B)

private theorem ec98938_7285_1_568 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (ec98938_7285_1_12 B) ec98938_7285_1_282 → @LE.le Real Real.instLE (ec98938_7285_1_285 s M R) (ec98938_7285_1_12 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_256 ec98938_7285_1_282) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_466 s M R B (ec98938_7285_1_285 s M R) (ec98938_7285_1_12 B) ec98938_7285_1_256 ec98938_7285_1_282 (ec98938_7285_1_555 s M R B)

private theorem ec98938_7285_1_569 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) ec98938_7285_1_95 (ec98938_7285_1_277 s) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_440 s M R B ec98938_7285_1_95 ec98938_7285_1_134 (ec98938_7285_1_277 s) (ec98938_7285_1_560 s M R B)

private theorem ec98938_7285_1_570 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98938_7285_1_134) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_95) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_441 s M R B ec98938_7285_1_95 ec98938_7285_1_134 (ec98938_7285_1_277 s) (ec98938_7285_1_560 s M R B)

private theorem ec98938_7285_1_571 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) ec98938_7285_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_95) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_443 s M R B ec98938_7285_1_95 ec98938_7285_1_134 (ec98938_7285_1_277 s) (ec98938_7285_1_560 s M R B)

private theorem ec98938_7285_1_572 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) ec98938_7285_1_142 ec98938_7285_1_241 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_124 M) ec98938_7285_1_142) (Nat.add ec98938_7285_1_243 ec98938_7285_1_241) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_449 s M R B (ec98938_7285_1_124 M) ec98938_7285_1_142 ec98938_7285_1_243 ec98938_7285_1_241 (ec98938_7285_1_561 s M R B)

private theorem ec98938_7285_1_573 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (ec98938_7285_1_157 M) ec98938_7285_1_346 → @LE.le Real Real.instLE (ec98938_7285_1_124 M) (ec98938_7285_1_157 M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_240 ec98938_7285_1_346) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_451 s M R B (ec98938_7285_1_124 M) (ec98938_7285_1_157 M) ec98938_7285_1_240 ec98938_7285_1_346 (ec98938_7285_1_562 s M R B)

private theorem ec98938_7285_1_574 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) ec98938_7285_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_95) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_461 s M R B ec98938_7285_1_95 ec98938_7285_1_134 (ec98938_7285_1_308 s M) (ec98938_7285_1_567 s M R B)

private theorem ec98938_7285_1_575 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) ec98938_7285_1_95 (ec98938_7285_1_308 s M) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_457 s M R B ec98938_7285_1_95 ec98938_7285_1_134 (ec98938_7285_1_308 s M) (ec98938_7285_1_567 s M R B)

private theorem ec98938_7285_1_576 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98938_7285_1_134) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_95) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_460 s M R B ec98938_7285_1_95 ec98938_7285_1_134 (ec98938_7285_1_308 s M) (ec98938_7285_1_567 s M R B)

private theorem ec98938_7285_1_577 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (ec98938_7285_1_157 M) ec98938_7285_1_346 → @LE.le Real Real.instLE (ec98938_7285_1_124 M) (ec98938_7285_1_157 M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_240 ec98938_7285_1_346) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_466 s M R B (ec98938_7285_1_124 M) (ec98938_7285_1_157 M) ec98938_7285_1_240 ec98938_7285_1_346 (ec98938_7285_1_566 s M R B)

private theorem ec98938_7285_1_578 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98938_7285_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_72) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_441 s M R B ec98938_7285_1_72 ec98938_7285_1_17 (ec98938_7285_1_228 s) (ec98938_7285_1_569 s M R B)

private theorem ec98938_7285_1_579 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) ec98938_7285_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_72) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_443 s M R B ec98938_7285_1_72 ec98938_7285_1_17 (ec98938_7285_1_228 s) (ec98938_7285_1_569 s M R B)

private theorem ec98938_7285_1_580 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) ec98938_7285_1_72 (ec98938_7285_1_228 s) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_440 s M R B ec98938_7285_1_72 ec98938_7285_1_17 (ec98938_7285_1_228 s) (ec98938_7285_1_569 s M R B)

private theorem ec98938_7285_1_581 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec98938_7285_1_134) (Nat.mul (nat_lit 1) ec98938_7285_1_238) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_448 s M R B ec98938_7285_1_134 ec98938_7285_1_238 (nat_lit 1) (ec98938_7285_1_571 s M R B)

private theorem ec98938_7285_1_582 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) ec98938_7285_1_17 ec98938_7285_1_226 → @Eq Real ec98938_7285_1_17 ec98938_7285_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_234 ec98938_7285_1_226) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_452 s M R B ec98938_7285_1_134 ec98938_7285_1_17 ec98938_7285_1_234 ec98938_7285_1_226 (ec98938_7285_1_570 s M R B)

private theorem ec98938_7285_1_583 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec98938_7285_1_134) (Nat.mul (nat_lit 1) ec98938_7285_1_238) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_469 s M R B ec98938_7285_1_134 ec98938_7285_1_238 (nat_lit 1) (ec98938_7285_1_574 s M R B)

private theorem ec98938_7285_1_584 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (ec98938_7285_1_156 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_72) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_461 s M R B ec98938_7285_1_72 (ec98938_7285_1_156 s M) (ec98938_7285_1_210 s) (ec98938_7285_1_575 s M R B)

private theorem ec98938_7285_1_585 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_156 s M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_72) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_460 s M R B ec98938_7285_1_72 (ec98938_7285_1_156 s M) (ec98938_7285_1_210 s) (ec98938_7285_1_575 s M R B)

private theorem ec98938_7285_1_586 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) ec98938_7285_1_72 (ec98938_7285_1_210 s) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_457 s M R B ec98938_7285_1_72 (ec98938_7285_1_156 s M) (ec98938_7285_1_210 s) (ec98938_7285_1_575 s M R B)

private theorem ec98938_7285_1_587 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) ec98938_7285_1_17 ec98938_7285_1_215 → @Eq Real ec98938_7285_1_17 ec98938_7285_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_234 ec98938_7285_1_215) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_471 s M R B ec98938_7285_1_134 ec98938_7285_1_17 ec98938_7285_1_234 ec98938_7285_1_215 (ec98938_7285_1_576 s M R B)

private theorem ec98938_7285_1_588 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) ec98938_7285_1_49 (ec98938_7285_1_179 s) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_440 s M R B ec98938_7285_1_49 ec98938_7285_1_14 (ec98938_7285_1_179 s) (ec98938_7285_1_580 s M R B)

private theorem ec98938_7285_1_589 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98938_7285_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_49) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_441 s M R B ec98938_7285_1_49 ec98938_7285_1_14 (ec98938_7285_1_179 s) (ec98938_7285_1_580 s M R B)

private theorem ec98938_7285_1_590 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) ec98938_7285_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_49) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_443 s M R B ec98938_7285_1_49 ec98938_7285_1_14 (ec98938_7285_1_179 s) (ec98938_7285_1_580 s M R B)

private theorem ec98938_7285_1_591 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec98938_7285_1_17) (Nat.mul (nat_lit 5) ec98938_7285_1_226) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_448 s M R B ec98938_7285_1_17 ec98938_7285_1_226 (nat_lit 5) (ec98938_7285_1_579 s M R B)

private theorem ec98938_7285_1_592 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec98938_7285_1_17)) (Nat.mul (nat_lit 10) ec98938_7285_1_222) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_454 s M R B ec98938_7285_1_17 ec98938_7285_1_222 (nat_lit 10) (ec98938_7285_1_578 s M R B)

private theorem ec98938_7285_1_593 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) ec98938_7285_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_49) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_461 s M R B ec98938_7285_1_49 ec98938_7285_1_17 (ec98938_7285_1_166 s) (ec98938_7285_1_586 s M R B)

private theorem ec98938_7285_1_594 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) ec98938_7285_1_49 (ec98938_7285_1_166 s) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_457 s M R B ec98938_7285_1_49 ec98938_7285_1_17 (ec98938_7285_1_166 s) (ec98938_7285_1_586 s M R B)

private theorem ec98938_7285_1_595 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98938_7285_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_49) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_460 s M R B ec98938_7285_1_49 ec98938_7285_1_17 (ec98938_7285_1_166 s) (ec98938_7285_1_586 s M R B)

private theorem ec98938_7285_1_596 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) ec98938_7285_1_142 ec98938_7285_1_241 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_156 s M) ec98938_7285_1_142) (Nat.add ec98938_7285_1_226 ec98938_7285_1_241) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_464 s M R B (ec98938_7285_1_156 s M) ec98938_7285_1_142 ec98938_7285_1_226 ec98938_7285_1_241 (ec98938_7285_1_584 s M R B)

private theorem ec98938_7285_1_597 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (ec98938_7285_1_47 s (ec98938_7285_1_124 M)) ec98938_7285_1_318 → @Eq Real (ec98938_7285_1_156 s M) (ec98938_7285_1_47 s (ec98938_7285_1_124 M)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_222 ec98938_7285_1_318) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_468 s M R B (ec98938_7285_1_156 s M) (ec98938_7285_1_47 s (ec98938_7285_1_124 M)) ec98938_7285_1_222 ec98938_7285_1_318 (ec98938_7285_1_585 s M R B)

private theorem ec98938_7285_1_598 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_161 s) (ec98938_7285_1_7 R)) (Nat.add ec98938_7285_1_296 ec98938_7285_1_265) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_449 s M R B (ec98938_7285_1_161 s) (ec98938_7285_1_7 R) ec98938_7285_1_296 ec98938_7285_1_265 (ec98938_7285_1_443 s M R B ec98938_7285_1_165 (ec98938_7285_1_161 s) (ec98938_7285_1_429 s M R B) (ec98938_7285_1_486 s M R B)) (ec98938_7285_1_532 s M R B)

private theorem ec98938_7285_1_599 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) ec98938_7285_1_22 (ec98938_7285_1_141 s) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_440 s M R B ec98938_7285_1_22 ec98938_7285_1_62 (ec98938_7285_1_141 s) (ec98938_7285_1_588 s M R B)

private theorem ec98938_7285_1_600 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) ec98938_7285_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_22) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_443 s M R B ec98938_7285_1_22 ec98938_7285_1_62 (ec98938_7285_1_141 s) (ec98938_7285_1_588 s M R B)

private theorem ec98938_7285_1_601 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98938_7285_1_62) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_22) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_441 s M R B ec98938_7285_1_22 ec98938_7285_1_62 (ec98938_7285_1_141 s) (ec98938_7285_1_588 s M R B)

private theorem ec98938_7285_1_602 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) ec98938_7285_1_29 ec98938_7285_1_231 → @Eq Real ec98938_7285_1_14 ec98938_7285_1_29 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_219 ec98938_7285_1_231) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_445 s M R B ec98938_7285_1_14 ec98938_7285_1_29 ec98938_7285_1_219 ec98938_7285_1_231 (ec98938_7285_1_589 s M R B)

private theorem ec98938_7285_1_603 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) ec98938_7285_1_15 ec98938_7285_1_301 → @Eq Real ec98938_7285_1_15 ec98938_7285_1_37 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_237 ec98938_7285_1_301) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_452 s M R B ec98938_7285_1_37 ec98938_7285_1_15 ec98938_7285_1_237 ec98938_7285_1_301 (ec98938_7285_1_592 s M R B)

private theorem ec98938_7285_1_604 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_161 s) (ec98938_7285_1_7 R)) (Nat.add ec98938_7285_1_296 ec98938_7285_1_265) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_464 s M R B (ec98938_7285_1_161 s) (ec98938_7285_1_7 R) ec98938_7285_1_296 ec98938_7285_1_265 (ec98938_7285_1_461 s M R B ec98938_7285_1_165 (ec98938_7285_1_161 s) (ec98938_7285_1_430 s M R B) (ec98938_7285_1_489 s M R B)) (ec98938_7285_1_535 s M R B)

private theorem ec98938_7285_1_605 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) ec98938_7285_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_22) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_461 s M R B ec98938_7285_1_22 ec98938_7285_1_14 (ec98938_7285_1_141 s) (ec98938_7285_1_594 s M R B)

private theorem ec98938_7285_1_606 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) ec98938_7285_1_22 (ec98938_7285_1_141 s) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_457 s M R B ec98938_7285_1_22 ec98938_7285_1_14 (ec98938_7285_1_141 s) (ec98938_7285_1_594 s M R B)

private theorem ec98938_7285_1_607 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98938_7285_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_22) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_460 s M R B ec98938_7285_1_22 ec98938_7285_1_14 (ec98938_7285_1_141 s) (ec98938_7285_1_594 s M R B)

private theorem ec98938_7285_1_608 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec98938_7285_1_17)) (Nat.mul (nat_lit 10) ec98938_7285_1_219) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_463 s M R B ec98938_7285_1_17 ec98938_7285_1_219 (nat_lit 10) (ec98938_7285_1_595 s M R B)

private theorem ec98938_7285_1_609 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec98938_7285_1_17) (Nat.mul (nat_lit 5) ec98938_7285_1_215) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_469 s M R B ec98938_7285_1_17 ec98938_7285_1_215 (nat_lit 5) (ec98938_7285_1_593 s M R B)

private theorem ec98938_7285_1_610 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) ec98938_7285_1_9 ec98938_7285_1_97 :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_440 s M R B ec98938_7285_1_9 (ec98938_7285_1_35 s) ec98938_7285_1_97 (ec98938_7285_1_599 s M R B)

private theorem ec98938_7285_1_611 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (ec98938_7285_1_35 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_9) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_443 s M R B ec98938_7285_1_9 (ec98938_7285_1_35 s) ec98938_7285_1_97 (ec98938_7285_1_599 s M R B)

private theorem ec98938_7285_1_612 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_35 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_9) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_441 s M R B ec98938_7285_1_9 (ec98938_7285_1_35 s) ec98938_7285_1_97 (ec98938_7285_1_599 s M R B)

private theorem ec98938_7285_1_613 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (ec98938_7285_1_35 s) ec98938_7285_1_198 → @LE.le Real Real.instLE ec98938_7285_1_62 (ec98938_7285_1_35 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_206 ec98938_7285_1_198) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_451 s M R B ec98938_7285_1_62 (ec98938_7285_1_35 s) ec98938_7285_1_206 ec98938_7285_1_198 (ec98938_7285_1_601 s M R B)

private theorem ec98938_7285_1_614 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (ec98938_7285_1_35 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 ec98938_7285_1_9) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_461 s M R B ec98938_7285_1_9 (ec98938_7285_1_35 s) ec98938_7285_1_97 (ec98938_7285_1_606 s M R B)

private theorem ec98938_7285_1_615 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_35 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 ec98938_7285_1_9) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_460 s M R B ec98938_7285_1_9 (ec98938_7285_1_35 s) ec98938_7285_1_97 (ec98938_7285_1_606 s M R B)

private theorem ec98938_7285_1_616 :
    ∀ (s M : Nat) (R B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) ec98938_7285_1_9 ec98938_7285_1_97 :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_457 s M R B ec98938_7285_1_9 (ec98938_7285_1_35 s) ec98938_7285_1_97 (ec98938_7285_1_606 s M R B)

private theorem ec98938_7285_1_617 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) ec98938_7285_1_29 ec98938_7285_1_224 → @Eq Real ec98938_7285_1_14 ec98938_7285_1_29 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_206 ec98938_7285_1_224) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_468 s M R B ec98938_7285_1_14 ec98938_7285_1_29 ec98938_7285_1_206 ec98938_7285_1_224 (ec98938_7285_1_607 s M R B)

private theorem ec98938_7285_1_618 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) ec98938_7285_1_15 ec98938_7285_1_301 → @Eq Real ec98938_7285_1_15 ec98938_7285_1_37 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_227 ec98938_7285_1_301) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_471 s M R B ec98938_7285_1_37 ec98938_7285_1_15 ec98938_7285_1_227 ec98938_7285_1_301 (ec98938_7285_1_608 s M R B)

private theorem ec98938_7285_1_619 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98938_7285_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 (nat_lit 1)) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_441 s M R B (nat_lit 1) ec98938_7285_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 140)) (ec98938_7285_1_610 s M R B)

private theorem ec98938_7285_1_620 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B)) ec98938_7285_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 (nat_lit 1)) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_443 s M R B (nat_lit 1) ec98938_7285_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 140)) (ec98938_7285_1_610 s M R B)

private theorem ec98938_7285_1_621 :
    ∀ (s M : Nat) (R B : Real), @Eq Real ec98938_7285_1_62 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add (nat_lit 0) ec98938_7285_1_205) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_452 s M R B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7285_1_62 (nat_lit 0) ec98938_7285_1_205 (ec98938_7285_1_447 s M R B) (ec98938_7285_1_600 s M R B)

private theorem ec98938_7285_1_622 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add (nat_lit 0) ec98938_7285_1_205) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_621 s M R B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.true)

private theorem ec98938_7285_1_623 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec98938_7285_1_35 s))) (Nat.mul (nat_lit 2) ec98938_7285_1_199) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_454 s M R B (ec98938_7285_1_35 s) ec98938_7285_1_199 (nat_lit 2) (ec98938_7285_1_612 s M R B)

private theorem ec98938_7285_1_624 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) ec98938_7285_1_14 ec98938_7285_1_215 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_35 s) ec98938_7285_1_14) (Nat.add ec98938_7285_1_198 ec98938_7285_1_215) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_449 s M R B (ec98938_7285_1_35 s) ec98938_7285_1_14 ec98938_7285_1_198 ec98938_7285_1_215 (ec98938_7285_1_611 s M R B)

private theorem ec98938_7285_1_625 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98938_7285_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183 (nat_lit 1)) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_460 s M R B (nat_lit 1) ec98938_7285_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 140)) (ec98938_7285_1_616 s M R B)

private theorem ec98938_7285_1_626 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) ec98938_7285_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183 (nat_lit 1)) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_461 s M R B (nat_lit 1) ec98938_7285_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 140)) (ec98938_7285_1_616 s M R B)

private theorem ec98938_7285_1_627 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec98938_7285_1_35 s))) (Nat.mul (nat_lit 2) ec98938_7285_1_199) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_463 s M R B (ec98938_7285_1_35 s) ec98938_7285_1_199 (nat_lit 2) (ec98938_7285_1_615 s M R B)

private theorem ec98938_7285_1_628 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) ec98938_7285_1_14 ec98938_7285_1_205 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_35 s) ec98938_7285_1_14) (Nat.add ec98938_7285_1_198 ec98938_7285_1_205) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_472 s M R B ec98938_7285_1_14 ec98938_7285_1_198 ec98938_7285_1_205 (ec98938_7285_1_614 s M R B)

private theorem ec98938_7285_1_629 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (ec98938_7285_1_124 M) ec98938_7285_1_243 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_35 s) (ec98938_7285_1_124 M)) (Nat.add ec98938_7285_1_198 ec98938_7285_1_243) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_472 s M R B (ec98938_7285_1_124 M) ec98938_7285_1_198 ec98938_7285_1_243 (ec98938_7285_1_614 s M R B)

private theorem ec98938_7285_1_630 :
    ∀ (s M : Nat) (R B : Real), @Eq Real ec98938_7285_1_15 ec98938_7285_1_37 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_237 ec98938_7285_1_301) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_603 s M R B (ec98938_7285_1_443 s M R B ec98938_7285_1_181 ec98938_7285_1_15 (ec98938_7285_1_435 s M R B) (ec98938_7285_1_442 s M R B))

private theorem ec98938_7285_1_631 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_237 ec98938_7285_1_301) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_630 s M R B ec98938_7285_1_60

private theorem ec98938_7285_1_632 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) ec98938_7285_1_134 ec98938_7285_1_238 → @Eq Real ec98938_7285_1_134 ec98938_7285_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_189 ec98938_7285_1_238) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_452 s M R B ec98938_7285_1_38 ec98938_7285_1_134 ec98938_7285_1_189 ec98938_7285_1_238 (ec98938_7285_1_619 s M R B)

private theorem ec98938_7285_1_633 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) ec98938_7285_1_317 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_217 ec98938_7285_1_317) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_450 s M R B ec98938_7285_1_217 ec98938_7285_1_317 Bool.false Bool.false (ec98938_7285_1_622 s M R B)

private theorem ec98938_7285_1_634 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (ec98938_7285_1_144 s) ec98938_7285_1_299 → @Eq Real (ec98938_7285_1_144 s) (ec98938_7285_1_59 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_209 ec98938_7285_1_299) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_452 s M R B (ec98938_7285_1_59 s) (ec98938_7285_1_144 s) ec98938_7285_1_209 ec98938_7285_1_299 (ec98938_7285_1_623 s M R B)

private theorem ec98938_7285_1_635 :
    ∀ (s M : Nat) (R B : Real), @LT.lt Real Real.instLT (ec98938_7285_1_12 B) (ec98938_7285_1_313 s M R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_283 ec98938_7285_1_272) Bool.true :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_506 s M R B (ec98938_7285_1_524 s M R B)

private theorem ec98938_7285_1_636 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_213 s M) (ec98938_7285_1_185 s R)) (Nat.add ec98938_7285_1_274 ec98938_7285_1_278) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_522 s M R B (ec98938_7285_1_509 s M R B)

private theorem ec98938_7285_1_637 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) ec98938_7285_1_134 ec98938_7285_1_238 → @Eq Real ec98938_7285_1_134 ec98938_7285_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_189 ec98938_7285_1_238) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_471 s M R B ec98938_7285_1_38 ec98938_7285_1_134 ec98938_7285_1_189 ec98938_7285_1_238 (ec98938_7285_1_625 s M R B)

private theorem ec98938_7285_1_638 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (ec98938_7285_1_144 s) ec98938_7285_1_299 → @Eq Real (ec98938_7285_1_144 s) (ec98938_7285_1_59 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_209 ec98938_7285_1_299) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_471 s M R B (ec98938_7285_1_59 s) (ec98938_7285_1_144 s) ec98938_7285_1_209 ec98938_7285_1_299 (ec98938_7285_1_627 s M R B)

private theorem ec98938_7285_1_639 :
    ∀ (s M : Nat) (R B : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7285_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add (nat_lit 0) ec98938_7285_1_196) Bool.true :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_453 s M R B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7285_1_38 (nat_lit 0) ec98938_7285_1_196 (ec98938_7285_1_447 s M R B) (ec98938_7285_1_620 s M R B)

private theorem ec98938_7285_1_640 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add (nat_lit 0) ec98938_7285_1_196) Bool.true :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_639 s M R B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845

private theorem ec98938_7285_1_641 :
    ∀ (s M : Nat) (R B : Real), @LT.lt Real Real.instLT (ec98938_7285_1_12 B) (ec98938_7285_1_313 s M R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_283 ec98938_7285_1_272) Bool.true :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_507 s M R B (ec98938_7285_1_528 s M R B)

private theorem ec98938_7285_1_642 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_213 s M) (ec98938_7285_1_185 s R)) (Nat.add ec98938_7285_1_274 ec98938_7285_1_278) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_527 s M R B (ec98938_7285_1_511 s M R B)

private theorem ec98938_7285_1_643 :
    ∀ (s M : Nat) (R B : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7285_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add (nat_lit 0) ec98938_7285_1_196) Bool.true :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_467 s M R B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7285_1_38 (nat_lit 0) ec98938_7285_1_196 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 (ec98938_7285_1_458 s M R B)) (ec98938_7285_1_626 s M R B)

private theorem ec98938_7285_1_644 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add (nat_lit 0) ec98938_7285_1_196) Bool.true :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_643 s M R B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845

private theorem ec98938_7285_1_645 :
    ∀ (s M : Nat) (R B : Real), @Eq Real ec98938_7285_1_15 ec98938_7285_1_37 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_227 ec98938_7285_1_301) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_618 s M R B (ec98938_7285_1_461 s M R B ec98938_7285_1_181 ec98938_7285_1_15 (ec98938_7285_1_436 s M R B) (ec98938_7285_1_459 s M R B))

private theorem ec98938_7285_1_646 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_227 ec98938_7285_1_301) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_645 s M R B ec98938_7285_1_60

private theorem ec98938_7285_1_647 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.mul (Nat.succ (nat_lit 2)) ec98938_7285_1_200) Bool.true :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_455 s M R B ec98938_7285_1_200 Bool.true (nat_lit 2) (ec98938_7285_1_640 s M R B)

private theorem ec98938_7285_1_648 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.mul (Nat.succ (nat_lit 2)) ec98938_7285_1_200) Bool.true :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_465 s M R B ec98938_7285_1_200 Bool.true (nat_lit 2) (ec98938_7285_1_644 s M R B)

private theorem ec98938_7285_1_649 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) ec98938_7285_1_316 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_347 ec98938_7285_1_316) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_470 s M R B ec98938_7285_1_347 ec98938_7285_1_316 Bool.false Bool.false (ec98938_7285_1_646 s M R B)

private theorem ec98938_7285_1_650 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_36 M) ec98938_7285_1_142) (Nat.add ec98938_7285_1_291 ec98938_7285_1_241) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_449 s M R B (ec98938_7285_1_36 M) ec98938_7285_1_142 ec98938_7285_1_291 ec98938_7285_1_241 (ec98938_7285_1_443 s M R B ec98938_7285_1_160 (ec98938_7285_1_36 M) (ec98938_7285_1_426 s M R B) (ec98938_7285_1_490 s M R B)) (ec98938_7285_1_581 s M R B)

private theorem ec98938_7285_1_651 :
    ∀ (s M : Nat) (R B : Real), @LE.le Real Real.instLE (ec98938_7285_1_285 s M R) (ec98938_7285_1_12 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_256 ec98938_7285_1_282) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_563 s M R B (ec98938_7285_1_501 s M R B)

private theorem ec98938_7285_1_652 :
    ∀ (s M : Nat) (R B : Real), @Eq Real (ec98938_7285_1_144 s) (ec98938_7285_1_59 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_209 ec98938_7285_1_299) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_634 s M R B (ec98938_7285_1_443 s M R B ec98938_7285_1_172 (ec98938_7285_1_144 s) (ec98938_7285_1_432 s M R B) (ec98938_7285_1_480 s M R B))

private theorem ec98938_7285_1_653 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_209 ec98938_7285_1_299) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_652 s M R B (ec98938_7285_1_118 s)

private theorem ec98938_7285_1_654 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_36 M) ec98938_7285_1_142) (Nat.add ec98938_7285_1_291 ec98938_7285_1_241) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_464 s M R B (ec98938_7285_1_36 M) ec98938_7285_1_142 ec98938_7285_1_291 ec98938_7285_1_241 (ec98938_7285_1_461 s M R B ec98938_7285_1_160 (ec98938_7285_1_36 M) (ec98938_7285_1_428 s M R B) (ec98938_7285_1_491 s M R B)) (ec98938_7285_1_583 s M R B)

private theorem ec98938_7285_1_655 :
    ∀ (s M : Nat) (R B : Real), @LE.le Real Real.instLE (ec98938_7285_1_285 s M R) (ec98938_7285_1_12 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_256 ec98938_7285_1_282) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_568 s M R B (ec98938_7285_1_504 s M R B)

private theorem ec98938_7285_1_656 :
    ∀ (s M : Nat) (R B : Real), @Eq Real (ec98938_7285_1_144 s) (ec98938_7285_1_59 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_209 ec98938_7285_1_299) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_638 s M R B (ec98938_7285_1_461 s M R B ec98938_7285_1_172 (ec98938_7285_1_144 s) (ec98938_7285_1_433 s M R B) (ec98938_7285_1_481 s M R B))

private theorem ec98938_7285_1_657 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_209 ec98938_7285_1_299) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_656 s M R B (ec98938_7285_1_118 s)

private theorem ec98938_7285_1_658 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) ec98938_7285_1_350 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_343 ec98938_7285_1_350) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_450 s M R B ec98938_7285_1_343 ec98938_7285_1_350 Bool.false Bool.false (ec98938_7285_1_653 s M R B)

private theorem ec98938_7285_1_659 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_268 s M) (ec98938_7285_1_7 R))) (Nat.add ec98938_7285_1_262 ec98938_7285_1_266) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_546 s M R B (ec98938_7285_1_533 s M R B)

private theorem ec98938_7285_1_660 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1024) (@instOfNatAtLeastTwo Real (nat_lit 1024) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1023) (instOfNatNat (nat_lit 1023))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1022) (instOfNatNat (nat_lit 1022))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@Nat.cast Real Real.instNatCast M)) R) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_256 ec98938_7285_1_282) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) (hB : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1024) (@instOfNatAtLeastTwo Real (nat_lit 1024) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1023) (instOfNatNat (nat_lit 1023))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1022) (instOfNatNat (nat_lit 1022))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@Nat.cast Real Real.instNatCast M)) R) B) ↦ ec98938_7285_1_651 s M R B (ec98938_7285_1_488 s M R hs hM hR B hB)

private theorem ec98938_7285_1_661 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_268 s M) (ec98938_7285_1_7 R))) (Nat.add ec98938_7285_1_262 ec98938_7285_1_266) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_553 s M R B (ec98938_7285_1_537 s M R B)

private theorem ec98938_7285_1_662 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1024) (@instOfNatAtLeastTwo Real (nat_lit 1024) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1023) (instOfNatNat (nat_lit 1023))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1022) (instOfNatNat (nat_lit 1022))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@Nat.cast Real Real.instNatCast M)) R) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_256 ec98938_7285_1_282) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) (hB : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1024) (@instOfNatAtLeastTwo Real (nat_lit 1024) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1023) (instOfNatNat (nat_lit 1023))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1022) (instOfNatNat (nat_lit 1022))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@Nat.cast Real Real.instNatCast M)) R) B) ↦ ec98938_7285_1_655 s M R B (ec98938_7285_1_488 s M R hs hM hR B hB)

private theorem ec98938_7285_1_663 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (ec98938_7285_1_285 s M R) ec98938_7285_1_255 → @Eq Real (ec98938_7285_1_285 s M R) (ec98938_7285_1_275 s M R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_341 ec98938_7285_1_255) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_452 s M R B (ec98938_7285_1_275 s M R) (ec98938_7285_1_285 s M R) ec98938_7285_1_341 ec98938_7285_1_255 (ec98938_7285_1_659 s M R B)

private theorem ec98938_7285_1_664 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1024) (@instOfNatAtLeastTwo Real (nat_lit 1024) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1023) (instOfNatNat (nat_lit 1023))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1022) (instOfNatNat (nat_lit 1022))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@Nat.cast Real Real.instNatCast M)) R) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) ec98938_7285_1_397 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_344 ec98938_7285_1_397) (Bool.or Bool.false Bool.true) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) (hB : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1024) (@instOfNatAtLeastTwo Real (nat_lit 1024) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1023) (instOfNatNat (nat_lit 1023))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1022) (instOfNatNat (nat_lit 1022))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@Nat.cast Real Real.instNatCast M)) R) B) ↦ ec98938_7285_1_450 s M R B ec98938_7285_1_344 ec98938_7285_1_397 Bool.false Bool.true (ec98938_7285_1_660 s M R hs hM hR B hB)

private theorem ec98938_7285_1_665 :
    ∀ (s M : Nat) (R B : Real), @Eq Real (ec98938_7285_1_268 s M) (ec98938_7285_1_260 s M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_355 ec98938_7285_1_263) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_559 s M R B (ec98938_7285_1_540 s M R B)

private theorem ec98938_7285_1_666 :
    ∀ (s M : Nat) (R B : Real), @Eq Real (ec98938_7285_1_185 s R) (ec98938_7285_1_177 s R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_276 ec98938_7285_1_353) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_514 s M R B (ec98938_7285_1_598 s M R B)

private theorem ec98938_7285_1_667 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (ec98938_7285_1_285 s M R) ec98938_7285_1_255 → @Eq Real (ec98938_7285_1_285 s M R) (ec98938_7285_1_275 s M R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_341 ec98938_7285_1_255) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_471 s M R B (ec98938_7285_1_275 s M R) (ec98938_7285_1_285 s M R) ec98938_7285_1_341 ec98938_7285_1_255 (ec98938_7285_1_661 s M R B)

private theorem ec98938_7285_1_668 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1024) (@instOfNatAtLeastTwo Real (nat_lit 1024) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1023) (instOfNatNat (nat_lit 1023))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1022) (instOfNatNat (nat_lit 1022))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@Nat.cast Real Real.instNatCast M)) R) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) ec98938_7285_1_351 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_344 ec98938_7285_1_351) (Bool.or Bool.false Bool.true) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) (hB : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1024) (@instOfNatAtLeastTwo Real (nat_lit 1024) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1023) (instOfNatNat (nat_lit 1023))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1022) (instOfNatNat (nat_lit 1022))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@Nat.cast Real Real.instNatCast M)) R) B) ↦ ec98938_7285_1_470 s M R B ec98938_7285_1_344 ec98938_7285_1_351 Bool.false Bool.true (ec98938_7285_1_662 s M R hs hM hR B hB)

private theorem ec98938_7285_1_669 :
    ∀ (s M : Nat) (R B : Real), @Eq Real (ec98938_7285_1_268 s M) (ec98938_7285_1_260 s M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_355 ec98938_7285_1_263) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_564 s M R B (ec98938_7285_1_544 s M R B)

private theorem ec98938_7285_1_670 :
    ∀ (s M : Nat) (R B : Real), @Eq Real (ec98938_7285_1_185 s R) (ec98938_7285_1_177 s R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_276 ec98938_7285_1_353) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_518 s M R B (ec98938_7285_1_604 s M R B)

private theorem ec98938_7285_1_671 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_276 ec98938_7285_1_353) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_666 s M R B (ec98938_7285_1_478 s M R hs hM hR)

private theorem ec98938_7285_1_672 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_276 ec98938_7285_1_353) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_670 s M R B (ec98938_7285_1_478 s M R hs hM hR)

private theorem ec98938_7285_1_673 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) ec98938_7285_1_384 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_379 ec98938_7285_1_384) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_450 s M R B ec98938_7285_1_379 ec98938_7285_1_384 Bool.false Bool.false (ec98938_7285_1_671 s M R hs hM hR B)

private theorem ec98938_7285_1_674 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) ec98938_7285_1_384 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_379 ec98938_7285_1_384) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_470 s M R B ec98938_7285_1_379 ec98938_7285_1_384 Bool.false Bool.false (ec98938_7285_1_672 s M R hs hM hR B)

private theorem ec98938_7285_1_675 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_355 ec98938_7285_1_263) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (B : Real) ↦ ec98938_7285_1_665 s M R B (ec98938_7285_1_483 s M hs hM)

private theorem ec98938_7285_1_676 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_355 ec98938_7285_1_263) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (B : Real) ↦ ec98938_7285_1_669 s M R B (ec98938_7285_1_483 s M hs hM)

private theorem ec98938_7285_1_677 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_124 M) ec98938_7285_1_142) (Nat.add ec98938_7285_1_243 ec98938_7285_1_241) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_572 s M R B (ec98938_7285_1_581 s M R B)

private theorem ec98938_7285_1_678 :
    ∀ (s M : Nat) (R B : Real), @Eq Real ec98938_7285_1_17 ec98938_7285_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_234 ec98938_7285_1_226) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_582 s M R B (ec98938_7285_1_579 s M R B)

private theorem ec98938_7285_1_679 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_234 ec98938_7285_1_226) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_678 s M R B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_s845 Bool.true)

private theorem ec98938_7285_1_680 :
    ∀ (s M : Nat) (R B : Real), @Eq Real (ec98938_7285_1_313 s M R) (ec98938_7285_1_309 s M R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_270 ec98938_7285_1_349) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_534 s M R B (ec98938_7285_1_636 s M R B)

private theorem ec98938_7285_1_681 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.mul (Nat.succ (nat_lit 4)) ec98938_7285_1_325) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_455 s M R B ec98938_7285_1_325 Bool.false (nat_lit 4) (ec98938_7285_1_679 s M R B)

private theorem ec98938_7285_1_682 :
    ∀ (s M : Nat) (R B : Real), @Eq Real (ec98938_7285_1_313 s M R) (ec98938_7285_1_309 s M R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_270 ec98938_7285_1_349) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_538 s M R B (ec98938_7285_1_642 s M R B)

private theorem ec98938_7285_1_683 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) ec98938_7285_1_373 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_327 ec98938_7285_1_373) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_450 s M R B ec98938_7285_1_327 ec98938_7285_1_373 Bool.false Bool.false (ec98938_7285_1_681 s M R B)

private theorem ec98938_7285_1_684 :
    ∀ (s M : Nat) (R B : Real), @Eq Real ec98938_7285_1_17 ec98938_7285_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_234 ec98938_7285_1_215) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_587 s M R B (ec98938_7285_1_593 s M R B)

private theorem ec98938_7285_1_685 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_234 ec98938_7285_1_215) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_684 s M R B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_s845 Bool.true)

private theorem ec98938_7285_1_686 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_156 s M) ec98938_7285_1_142) (Nat.add ec98938_7285_1_226 ec98938_7285_1_241) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_596 s M R B (ec98938_7285_1_583 s M R B)

private theorem ec98938_7285_1_687 :
    ∀ (s M : Nat) (R B : Real), @Eq Real ec98938_7285_1_14 ec98938_7285_1_29 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_219 ec98938_7285_1_231) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_602 s M R B (ec98938_7285_1_591 s M R B)

private theorem ec98938_7285_1_688 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_219 ec98938_7285_1_231) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_687 s M R B ec98938_7285_1_53

private theorem ec98938_7285_1_689 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_35 s) (ec98938_7285_1_124 M)) (Nat.add ec98938_7285_1_198 ec98938_7285_1_243) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_629 s M R B (ec98938_7285_1_565 s M R B)

private theorem ec98938_7285_1_690 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.mul (Nat.succ (nat_lit 4)) ec98938_7285_1_319) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_465 s M R B ec98938_7285_1_319 Bool.false (nat_lit 4) (ec98938_7285_1_685 s M R B)

private theorem ec98938_7285_1_691 :
    ∀ (s M : Nat) (R B : Real), @Eq Real ec98938_7285_1_134 ec98938_7285_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_189 ec98938_7285_1_238) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_632 s M R B (ec98938_7285_1_571 s M R B)

private theorem ec98938_7285_1_692 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_189 ec98938_7285_1_238) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_691 s M R B ec98938_7285_1_164

private theorem ec98938_7285_1_693 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) ec98938_7285_1_395 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_321 ec98938_7285_1_395) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_450 s M R B ec98938_7285_1_321 ec98938_7285_1_395 Bool.false Bool.false (ec98938_7285_1_688 s M R B)

private theorem ec98938_7285_1_694 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) ec98938_7285_1_372 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_326 ec98938_7285_1_372) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_470 s M R B ec98938_7285_1_326 ec98938_7285_1_372 Bool.false Bool.false (ec98938_7285_1_690 s M R B)

private theorem ec98938_7285_1_695 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_444 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_35 s) ec98938_7285_1_14) (Nat.add ec98938_7285_1_198 ec98938_7285_1_215) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_624 s M R B (ec98938_7285_1_590 s M R B)

private theorem ec98938_7285_1_696 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.mul (Nat.succ (nat_lit 2)) ec98938_7285_1_315) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_455 s M R B ec98938_7285_1_315 Bool.false (nat_lit 2) (ec98938_7285_1_692 s M R B)

private theorem ec98938_7285_1_697 :
    ∀ (s M : Nat) (R B : Real), @Eq Real ec98938_7285_1_134 ec98938_7285_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_189 ec98938_7285_1_238) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_637 s M R B (ec98938_7285_1_574 s M R B)

private theorem ec98938_7285_1_698 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_189 ec98938_7285_1_238) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_697 s M R B ec98938_7285_1_164

private theorem ec98938_7285_1_699 :
    ∀ (s M : Nat) (R B : Real), @LE.le Real Real.instLE ec98938_7285_1_62 (ec98938_7285_1_35 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_206 ec98938_7285_1_198) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_613 s M R B (ec98938_7285_1_611 s M R B)

private theorem ec98938_7285_1_700 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98938_7285_1_213 s M)) ec98938_7285_1_273 → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 140) ec98938_7285_1_183 (Nat.add (Nat.add ec98938_7285_1_456 ec98938_7285_1_475) (Nat.mul (Nat.succ n) (Nat.add ec98938_7285_1_273 (Nat.add ec98938_7285_1_226 ec98938_7285_1_241))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (Nat.add ec98938_7285_1_456 ec98938_7285_1_475) Bool.true → @LT.lt Real Real.instLT (ec98938_7285_1_242 s M) (ec98938_7285_1_213 s M) :=
  fun (s M : Nat) (R B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B) (Nat.add ec98938_7285_1_456 ec98938_7285_1_475) (ec98938_7285_1_242 s M) (ec98938_7285_1_213 s M) (Nat.add ec98938_7285_1_226 ec98938_7285_1_241) ec98938_7285_1_273 (ec98938_7285_1_686 s M R B)

private theorem ec98938_7285_1_701 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_206 ec98938_7285_1_198) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (B : Real) ↦ ec98938_7285_1_699 s M R B (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.true ec98938_7285_1_38 (ec98938_7285_1_13 s) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 s).2 (ec98938_7285_1_259 s hs)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)

private theorem ec98938_7285_1_702 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.mul (Nat.succ (nat_lit 2)) ec98938_7285_1_315) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_465 s M R B ec98938_7285_1_315 Bool.false (nat_lit 2) (ec98938_7285_1_698 s M R B)

private theorem ec98938_7285_1_703 :
    ∀ (s M : Nat) (R B : Real), @Eq Real ec98938_7285_1_14 ec98938_7285_1_29 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_206 ec98938_7285_1_224) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_617 s M R B (ec98938_7285_1_609 s M R B)

private theorem ec98938_7285_1_704 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_206 ec98938_7285_1_224) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_703 s M R B ec98938_7285_1_53

private theorem ec98938_7285_1_705 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) ec98938_7285_1_375 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_311 ec98938_7285_1_375) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (B : Real) ↦ ec98938_7285_1_450 s M R B ec98938_7285_1_311 ec98938_7285_1_375 Bool.false Bool.false (ec98938_7285_1_701 s M R hs B)

private theorem ec98938_7285_1_706 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_458 s M R B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_35 s) ec98938_7285_1_14) (Nat.add ec98938_7285_1_198 ec98938_7285_1_205) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_628 s M R B (ec98938_7285_1_605 s M R B)

private theorem ec98938_7285_1_707 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) ec98938_7285_1_343 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_317 ec98938_7285_1_343) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_470 s M R B ec98938_7285_1_317 ec98938_7285_1_343 Bool.false Bool.false (ec98938_7285_1_702 s M R B)

private theorem ec98938_7285_1_708 :
    ∀ (s M : Nat) (R B : Real), @LE.le Real Real.instLE (ec98938_7285_1_124 M) (ec98938_7285_1_157 M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_240 ec98938_7285_1_346) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_573 s M R B (ec98938_7285_1_650 s M R B)

private theorem ec98938_7285_1_709 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_270 ec98938_7285_1_349) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_680 s M R B (ec98938_7285_1_495 s M R hs hM hR)

private theorem ec98938_7285_1_710 :
    ∀ (s M : Nat) (R B : Real), @LE.le Real Real.instLE (ec98938_7285_1_124 M) (ec98938_7285_1_157 M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_240 ec98938_7285_1_346) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_577 s M R B (ec98938_7285_1_654 s M R B)

private theorem ec98938_7285_1_711 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_270 ec98938_7285_1_349) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_682 s M R B (ec98938_7285_1_495 s M R hs hM hR)

private theorem ec98938_7285_1_712 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) ec98938_7285_1_380 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_377 ec98938_7285_1_380) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_450 s M R B ec98938_7285_1_377 ec98938_7285_1_380 Bool.false Bool.false (ec98938_7285_1_709 s M R hs hM hR B)

private theorem ec98938_7285_1_713 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) ec98938_7285_1_380 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_377 ec98938_7285_1_380) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_470 s M R B ec98938_7285_1_377 ec98938_7285_1_380 Bool.false Bool.false (ec98938_7285_1_711 s M R hs hM hR B)

private theorem ec98938_7285_1_714 :
    ∀ (s M : Nat) (R B : Real), @Eq Real (ec98938_7285_1_285 s M R) (ec98938_7285_1_275 s M R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_341 ec98938_7285_1_255) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_663 s M R B (ec98938_7285_1_547 s M R B)

private theorem ec98938_7285_1_715 :
    ∀ (s M : Nat) (R B : Real), @Eq Real (ec98938_7285_1_161 s) (ec98938_7285_1_91 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_295 ec98938_7285_1_314) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_445 s M R B (ec98938_7285_1_161 s) (ec98938_7285_1_91 s) ec98938_7285_1_295 ec98938_7285_1_314 (ec98938_7285_1_441 s M R B ec98938_7285_1_165 (ec98938_7285_1_161 s) (ec98938_7285_1_429 s M R B) (ec98938_7285_1_486 s M R B)) (ec98938_7285_1_695 s M R B)

private theorem ec98938_7285_1_716 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_295 ec98938_7285_1_314) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (B : Real) ↦ ec98938_7285_1_715 s M R B (ec98938_7285_1_348 s hs)

private theorem ec98938_7285_1_717 :
    ∀ (s M : Nat) (R : Real), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_240 ec98938_7285_1_346) Bool.false :=
  fun (s M : Nat) (R : Real) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (B : Real) ↦ ec98938_7285_1_708 s M R B (ec98938_7285_1_485 M hM)

private theorem ec98938_7285_1_718 :
    ∀ (s M : Nat) (R B : Real), @Eq Real (ec98938_7285_1_285 s M R) (ec98938_7285_1_275 s M R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_341 ec98938_7285_1_255) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_667 s M R B (ec98938_7285_1_556 s M R B)

private theorem ec98938_7285_1_719 :
    ∀ (s M : Nat) (R : Real), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) ec98938_7285_1_212 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_376 ec98938_7285_1_212) (Bool.or Bool.false Bool.true) :=
  fun (s M : Nat) (R : Real) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (B : Real) ↦ ec98938_7285_1_450 s M R B ec98938_7285_1_376 ec98938_7285_1_212 Bool.false Bool.true (ec98938_7285_1_717 s M R hM B)

private theorem ec98938_7285_1_720 :
    ∀ (s M : Nat) (R : Real), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_240 ec98938_7285_1_346) Bool.false :=
  fun (s M : Nat) (R : Real) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (B : Real) ↦ ec98938_7285_1_710 s M R B (ec98938_7285_1_485 M hM)

private theorem ec98938_7285_1_721 :
    ∀ (s M : Nat) (R B : Real), @LE.le Real Real.instLE (ec98938_7285_1_213 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_124 M) ec98938_7285_1_142) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_273 ec98938_7285_1_329) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_523 s M R B (ec98938_7285_1_677 s M R B)

private theorem ec98938_7285_1_722 :
    ∀ (s M : Nat) (R B : Real), @Eq Real (ec98938_7285_1_161 s) (ec98938_7285_1_91 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_295 ec98938_7285_1_312) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_468 s M R B (ec98938_7285_1_161 s) (ec98938_7285_1_91 s) ec98938_7285_1_295 ec98938_7285_1_312 (ec98938_7285_1_460 s M R B ec98938_7285_1_165 (ec98938_7285_1_161 s) (ec98938_7285_1_430 s M R B) (ec98938_7285_1_489 s M R B)) (ec98938_7285_1_706 s M R B)

private theorem ec98938_7285_1_723 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_295 ec98938_7285_1_312) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (B : Real) ↦ ec98938_7285_1_722 s M R B (ec98938_7285_1_348 s hs)

private theorem ec98938_7285_1_724 :
    ∀ (s M : Nat) (R : Real), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) ec98938_7285_1_212 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_376 ec98938_7285_1_212) (Bool.or Bool.false Bool.true) :=
  fun (s M : Nat) (R : Real) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (B : Real) ↦ ec98938_7285_1_470 s M R B ec98938_7285_1_376 ec98938_7285_1_212 Bool.false Bool.true (ec98938_7285_1_720 s M R hM B)

private theorem ec98938_7285_1_725 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_343 ec98938_7285_1_350) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_658 s M R B (ec98938_7285_1_631 s M R B)

private theorem ec98938_7285_1_726 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_379 ec98938_7285_1_384) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_673 s M R hs hM hR B (ec98938_7285_1_552 s M R hs B)

private theorem ec98938_7285_1_727 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_341 ec98938_7285_1_255) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_714 s M R B (ec98938_7285_1_487 s M R hs hM hR)

private theorem ec98938_7285_1_728 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) ec98938_7285_1_404 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_391 ec98938_7285_1_404) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_450 s M R B ec98938_7285_1_391 ec98938_7285_1_404 Bool.false Bool.false (ec98938_7285_1_725 s M R B)

private theorem ec98938_7285_1_729 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_379 ec98938_7285_1_384) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_674 s M R hs hM hR B (ec98938_7285_1_558 s M R hs B)

private theorem ec98938_7285_1_730 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) ec98938_7285_1_393 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_408 ec98938_7285_1_393) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_450 s M R B ec98938_7285_1_408 ec98938_7285_1_393 Bool.false Bool.false (ec98938_7285_1_726 s M R hs hM hR B)

private theorem ec98938_7285_1_731 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_341 ec98938_7285_1_255) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_718 s M R B (ec98938_7285_1_487 s M R hs hM hR)

private theorem ec98938_7285_1_732 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) ec98938_7285_1_402 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_408 ec98938_7285_1_402) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_470 s M R B ec98938_7285_1_408 ec98938_7285_1_402 Bool.false Bool.false (ec98938_7285_1_729 s M R hs hM hR B)

private theorem ec98938_7285_1_733 :
    ∀ (s M : Nat) (R B : Real) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 140) ec98938_7285_1_183 (Nat.add (Nat.add ec98938_7285_1_456 ec98938_7285_1_475) (Nat.mul (Nat.succ n) (Nat.add ec98938_7285_1_273 (Nat.add ec98938_7285_1_226 ec98938_7285_1_241))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (Nat.add ec98938_7285_1_456 ec98938_7285_1_475) Bool.true → @LT.lt Real Real.instLT (ec98938_7285_1_242 s M) (ec98938_7285_1_213 s M) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_700 s M R B (ec98938_7285_1_521 s M R B)

private theorem ec98938_7285_1_734 :
    ∀ (s M : Nat) (R B : Real), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 140) ec98938_7285_1_183 (Nat.add (Nat.add ec98938_7285_1_456 ec98938_7285_1_475) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add ec98938_7285_1_273 (Nat.add ec98938_7285_1_226 ec98938_7285_1_241))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (Nat.add ec98938_7285_1_456 ec98938_7285_1_475) Bool.true → @LT.lt Real Real.instLT (ec98938_7285_1_242 s M) (ec98938_7285_1_213 s M) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_733 s M R B (nat_lit 0)

private theorem ec98938_7285_1_735 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_439 s M R B)) (Nat.add ec98938_7285_1_456 ec98938_7285_1_475) Bool.true → @LT.lt Real Real.instLT (ec98938_7285_1_242 s M) (ec98938_7285_1_213 s M) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_734 s M R B ((by decide +kernel))

private theorem ec98938_7285_1_736 :
    ∀ (s M : Nat) (R B : Real), @Eq Real (ec98938_7285_1_156 s M) (ec98938_7285_1_47 s (ec98938_7285_1_124 M)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_222 ec98938_7285_1_318) Bool.false :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_597 s M R B (ec98938_7285_1_689 s M R B)

private theorem ec98938_7285_1_737 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_222 ec98938_7285_1_318) Bool.false :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (B : Real) ↦ ec98938_7285_1_736 s M R B ((ec98938_7285_1_138 s M).2.2.2.2.2.2.2.2.2.2.1 ((ec98938_7285_1_138 s M).1 (ec98938_7285_1_259 s hs) (ec98938_7285_1_479 M)))

private theorem ec98938_7285_1_738 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) ec98938_7285_1_375 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_358 ec98938_7285_1_375) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (B : Real) ↦ ec98938_7285_1_470 s M R B ec98938_7285_1_358 ec98938_7285_1_375 Bool.false Bool.false (ec98938_7285_1_737 s M R hs B)

private theorem ec98938_7285_1_739 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_217 ec98938_7285_1_317) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_633 s M R B (ec98938_7285_1_696 s M R B)

private theorem ec98938_7285_1_740 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_347 ec98938_7285_1_316) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_649 s M R B (ec98938_7285_1_704 s M R B)

private theorem ec98938_7285_1_741 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) ec98938_7285_1_394 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_383 ec98938_7285_1_394) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_470 s M R B ec98938_7285_1_383 ec98938_7285_1_394 Bool.false Bool.false (ec98938_7285_1_740 s M R B)

private theorem ec98938_7285_1_742 :
    ∀ (s M : Nat) (R B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_317 ec98938_7285_1_343) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_707 s M R B (ec98938_7285_1_657 s M R B)

private theorem ec98938_7285_1_743 :
    ∀ (s M : Nat) (R : Real), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_376 ec98938_7285_1_212) (Bool.or Bool.false Bool.true) :=
  fun (s M : Nat) (R : Real) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (B : Real) ↦ ec98938_7285_1_719 s M R hM B (ec98938_7285_1_647 s M R B)

private theorem ec98938_7285_1_744 :
    ∀ (s M : Nat) (R : Real), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) ec98938_7285_1_356 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_388 ec98938_7285_1_356) (Bool.or Bool.true Bool.false) :=
  fun (s M : Nat) (R : Real) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (B : Real) ↦ ec98938_7285_1_450 s M R B ec98938_7285_1_388 ec98938_7285_1_356 Bool.true Bool.false (ec98938_7285_1_743 s M R hM B)

private theorem ec98938_7285_1_745 :
    ∀ (s M : Nat) (R : Real), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_376 ec98938_7285_1_212) (Bool.or Bool.false Bool.true) :=
  fun (s M : Nat) (R : Real) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (B : Real) ↦ ec98938_7285_1_724 s M R hM B (ec98938_7285_1_648 s M R B)

private theorem ec98938_7285_1_746 :
    ∀ (s M : Nat) (R : Real), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) ec98938_7285_1_382 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_388 ec98938_7285_1_382) (Bool.or Bool.true Bool.false) :=
  fun (s M : Nat) (R : Real) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (B : Real) ↦ ec98938_7285_1_470 s M R B ec98938_7285_1_388 ec98938_7285_1_382 Bool.true Bool.false (ec98938_7285_1_745 s M R hM B)

private theorem ec98938_7285_1_747 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_377 ec98938_7285_1_380) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_712 s M R hs hM hR B (ec98938_7285_1_675 s M R hs hM B)

private theorem ec98938_7285_1_748 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) ec98938_7285_1_410 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_406 ec98938_7285_1_410) (Bool.or Bool.false Bool.true) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_450 s M R B ec98938_7285_1_406 ec98938_7285_1_410 Bool.false Bool.true (ec98938_7285_1_747 s M R hs hM hR B)

private theorem ec98938_7285_1_749 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_377 ec98938_7285_1_380) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_713 s M R hs hM hR B (ec98938_7285_1_676 s M R hs hM B)

private theorem ec98938_7285_1_750 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) ec98938_7285_1_392 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_406 ec98938_7285_1_392) (Bool.or Bool.false Bool.true) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_470 s M R B ec98938_7285_1_406 ec98938_7285_1_392 Bool.false Bool.true (ec98938_7285_1_749 s M R hs hM hR B)

private theorem ec98938_7285_1_751 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_327 ec98938_7285_1_373) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (B : Real) ↦ ec98938_7285_1_683 s M R B (ec98938_7285_1_716 s M R hs B)

private theorem ec98938_7285_1_752 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_326 ec98938_7285_1_372) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (B : Real) ↦ ec98938_7285_1_694 s M R B (ec98938_7285_1_723 s M R hs B)

private theorem ec98938_7285_1_753 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_311 ec98938_7285_1_375) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_705 s M R hs B (ec98938_7285_1_727 s M R hs hM hR B)

private theorem ec98938_7285_1_754 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_358 ec98938_7285_1_375) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_738 s M R hs B (ec98938_7285_1_731 s M R hs hM hR B)

private theorem ec98938_7285_1_755 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_321 ec98938_7285_1_395) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (B : Real) ↦ ec98938_7285_1_693 s M R B (ec98938_7285_1_751 s M R hs B)

private theorem ec98938_7285_1_756 :
    ∀ (s M : Nat) (R : Real), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_388 ec98938_7285_1_356) (Bool.or Bool.true Bool.false) :=
  fun (s M : Nat) (R : Real) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (B : Real) ↦ ec98938_7285_1_744 s M R hM B (ec98938_7285_1_739 s M R B)

private theorem ec98938_7285_1_757 :
    ∀ (s M : Nat) (R : Real), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) ec98938_7285_1_422 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_405 ec98938_7285_1_422) (Bool.or Bool.true Bool.false) :=
  fun (s M : Nat) (R : Real) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (B : Real) ↦ ec98938_7285_1_450 s M R B ec98938_7285_1_405 ec98938_7285_1_422 Bool.true Bool.false (ec98938_7285_1_756 s M R hM B)

private theorem ec98938_7285_1_758 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_408 ec98938_7285_1_393) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_730 s M R hs hM hR B (ec98938_7285_1_753 s M R hs hM hR B)

private theorem ec98938_7285_1_759 :
    ∀ (s M : Nat) (R : Real), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_388 ec98938_7285_1_382) (Bool.or Bool.true Bool.false) :=
  fun (s M : Nat) (R : Real) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (B : Real) ↦ ec98938_7285_1_746 s M R hM B (ec98938_7285_1_742 s M R B)

private theorem ec98938_7285_1_760 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) ec98938_7285_1_434 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_427 ec98938_7285_1_434) (Bool.or Bool.false Bool.true) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_450 s M R B ec98938_7285_1_427 ec98938_7285_1_434 Bool.false Bool.true (ec98938_7285_1_758 s M R hs hM hR B)

private theorem ec98938_7285_1_761 :
    ∀ (s M : Nat) (R : Real), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) ec98938_7285_1_415 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_413 ec98938_7285_1_415) (Bool.or Bool.true Bool.false) :=
  fun (s M : Nat) (R : Real) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (B : Real) ↦ ec98938_7285_1_470 s M R B ec98938_7285_1_413 ec98938_7285_1_415 Bool.true Bool.false (ec98938_7285_1_759 s M R hM B)

private theorem ec98938_7285_1_762 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_383 ec98938_7285_1_394) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (B : Real) ↦ ec98938_7285_1_741 s M R B (ec98938_7285_1_752 s M R hs B)

private theorem ec98938_7285_1_763 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_408 ec98938_7285_1_402) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_732 s M R hs hM hR B (ec98938_7285_1_754 s M R hs hM hR B)

private theorem ec98938_7285_1_764 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) ec98938_7285_1_424 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_431 ec98938_7285_1_424) (Bool.or Bool.false Bool.true) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) ↦ ec98938_7285_1_470 s M R B ec98938_7285_1_431 ec98938_7285_1_424 Bool.false Bool.true (ec98938_7285_1_763 s M R hs hM hR B)

private theorem ec98938_7285_1_765 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_391 ec98938_7285_1_404) (Bool.or Bool.false Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (B : Real) ↦ ec98938_7285_1_728 s M R B (ec98938_7285_1_755 s M R hs B)

private theorem ec98938_7285_1_766 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_413 ec98938_7285_1_415) (Bool.or Bool.true Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (B : Real) ↦ ec98938_7285_1_761 s M R hM B (ec98938_7285_1_762 s M R hs B)

private theorem ec98938_7285_1_767 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) ec98938_7285_1_475 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_458 s M R B) (Nat.add ec98938_7285_1_456 ec98938_7285_1_475) (Bool.or Bool.true Bool.true) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (B : Real) ↦ ec98938_7285_1_470 s M R B ec98938_7285_1_456 ec98938_7285_1_475 Bool.true Bool.true (ec98938_7285_1_766 s M R hs hM B)

private theorem ec98938_7285_1_768 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_405 ec98938_7285_1_422) (Bool.or Bool.true Bool.false) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (B : Real) ↦ ec98938_7285_1_757 s M R hM B (ec98938_7285_1_765 s M R hs B)

private theorem ec98938_7285_1_769 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) ec98938_7285_1_476 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_444 s M R B) (Nat.add ec98938_7285_1_473 ec98938_7285_1_476) (Bool.or Bool.true Bool.true) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (B : Real) ↦ ec98938_7285_1_450 s M R B ec98938_7285_1_473 ec98938_7285_1_476 Bool.true Bool.true (ec98938_7285_1_768 s M R hs hM B)

private theorem ec98938_7285_1_770 :
    ∀ (s M : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec98938_7285_1_202 s M)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec98938_7285_1_202 s M))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec98938_7285_1_202 s M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  fun (s M : Nat) ↦ ec98938_7285_1_229 s M

private theorem ec98938_7285_1_773 :
    ∀ (s M : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M) ec98938_7285_1_45 (ec98938_7285_1_323 s M) :=
  fun (s M : Nat) ↦ ec98938_7285_1_411 s M

private theorem ec98938_7285_1_775 :
    ∀ (s M : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M)) (ec98938_7285_1_202 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_69 (nat_lit 1)) :=
  fun (s M : Nat) ↦ ec98938_7285_1_474 s M

private theorem ec98938_7285_1_776 :
    ∀ (s M k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_362 s M) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_362 s M) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_362 s M) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s M : Nat) ↦ ec98938_7285_1_367 s M

private theorem ec98938_7285_1_777 :
    ∀ (s M : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M) ec98938_7285_1_69 (ec98938_7285_1_354 s M) :=
  fun (s M : Nat) ↦ ec98938_7285_1_359 s M

private theorem ec98938_7285_1_779 :
    ∀ (s M : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_362 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_362 s M) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_362 s M) (Nat.add k l) Bool.false :=
  fun (s M : Nat) ↦ ec98938_7285_1_365 s M

private theorem ec98938_7285_1_781 :
    ∀ (s M k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_362 s M) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7285_1_362 s M) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s M : Nat) ↦ ec98938_7285_1_364 s M

private theorem ec98938_7285_1_782 :
    ∀ (s M : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7285_1_202 s M) :=
  fun (s M : Nat) ↦ ec98938_7285_1_492 s M

private theorem ec98938_7285_1_784 :
    ∀ (s M d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_69 d) :=
  fun (s M : Nat) ↦ ec98938_7285_1_360 s M

private theorem ec98938_7285_1_786 :
    ∀ (s M : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M) ec98938_7285_1_20 (ec98938_7285_1_288 s M) :=
  fun (s M : Nat) ↦ ec98938_7285_1_425 s M

private theorem ec98938_7285_1_788 :
    ∀ (s M : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_362 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7285_1_362 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s M : Nat) ↦ ec98938_7285_1_366 s M

private theorem ec98938_7285_1_789 :
    ∀ (s M d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_69 d) :=
  fun (s M : Nat) ↦ ec98938_7285_1_361 s M

private theorem ec98938_7285_1_791 :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1024) (@instOfNatAtLeastTwo Real (nat_lit 1024) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1023) (instOfNatNat (nat_lit 1023))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1022) (instOfNatNat (nat_lit 1022))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@Nat.cast Real Real.instNatCast M)) R) B → Not (@LE.le Real Real.instLE (ec98938_7285_1_310 s M R) B) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_790 s M R)) :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) (hB : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1024) (@instOfNatAtLeastTwo Real (nat_lit 1024) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1023) (instOfNatNat (nat_lit 1023))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1022) (instOfNatNat (nat_lit 1022))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@Nat.cast Real Real.instNatCast M)) R) B) (h : Not (@LE.le Real Real.instLE (ec98938_7285_1_310 s M R) B)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s845 Bool.true B (ec98938_7285_1_790 s M R) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s845 (ec98938_7285_1_790 s M R) B h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7285_1_279 s M R) B (ec98938_7285_1_484 s M R hs hM hR) hB)

private theorem ec98938_7285_1_792_s845_oai :
    ∀ (s M : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R → ∀ (B : Real), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1024) (@instOfNatAtLeastTwo Real (nat_lit 1024) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1023) (instOfNatNat (nat_lit 1023))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1022) (instOfNatNat (nat_lit 1022))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@Nat.cast Real Real.instNatCast M)) R) B → Not (@LE.le Real Real.instLE (ec98938_7285_1_310 s M R) B) → False :=
  fun (s M : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) (hM : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) M) (hR : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast M) R) (B : Real) (hB : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1024) (@instOfNatAtLeastTwo Real (nat_lit 1024) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1023) (instOfNatNat (nat_lit 1023))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1022) (instOfNatNat (nat_lit 1022))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@Nat.cast Real Real.instNatCast M)) R) B) (h : Not (@LE.le Real Real.instLE (ec98938_7285_1_310 s M R) B)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s845 (nat_lit 140) ec98938_7285_1_183 (ec98938_7285_1_437 s M R B) (Nat.add ec98938_7285_1_473 ec98938_7285_1_476) (ec98938_7285_1_769 s M R hs hM B (ec98938_7285_1_760 s M R hs hM hR B (ec98938_7285_1_748 s M R hs hM hR B (ec98938_7285_1_664 s M R hs hM hR B hB (ec98938_7285_1_450 s M R B ec98938_7285_1_351 ec98938_7285_1_374 Bool.true Bool.false (ec98938_7285_1_635 s M R B (ec98938_7285_1_791 s M R hs hM hR B hB h)) (ec98938_7285_1_721 s M R B (ec98938_7285_1_770 s M (ec98938_7285_1_119 M) (ec98938_7285_1_782 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M) (Nat.add ec98938_7285_1_203 ec98938_7285_1_284) (ec98938_7285_1_780 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec98938_7285_1_119 M)) ec98938_7285_1_87 (Nat.mul (nat_lit 2) ec98938_7285_1_107) (ec98938_7285_1_775 s M) (ec98938_7285_1_788 s M (ec98938_7285_1_119 M) ec98938_7285_1_107 (nat_lit 2) (ec98938_7285_1_784 s M ec98938_7285_1_3 (ec98938_7285_1_119 M) (ec98938_7285_1_787 s M) (ec98938_7285_1_786 s M))) (nat_lit 0) ((by decide +kernel)) Bool.true (ec98938_7285_1_776 s M ec98938_7285_1_203 ec98938_7285_1_284 Bool.false Bool.true (ec98938_7285_1_781 s M ec98938_7285_1_195 Bool.false (nat_lit 1) (ec98938_7285_1_779 s M (ec98938_7285_1_780 s M) (ec98938_7285_1_188 s M) ec98938_7285_1_90 ec98938_7285_1_153 (ec98938_7285_1_784 s M (nat_lit 1) (ec98938_7285_1_780 s M) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec98938_7285_1_438 s M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 (ec98938_7285_1_774 s M) (ec98938_7285_1_119 M) (ec98938_7285_1_771 s M) ec98938_7285_1_106 ec98938_7285_1_114 (ec98938_7285_1_789 s M ec98938_7285_1_3 (ec98938_7285_1_119 M) (ec98938_7285_1_787 s M) (ec98938_7285_1_786 s M)) (ec98938_7285_1_789 s M ec98938_7285_1_20 (ec98938_7285_1_771 s M) (ec98938_7285_1_778 s M) (ec98938_7285_1_773 s M))) (ec98938_7285_1_174 s M))) (ec98938_7285_1_776 s M ec98938_7285_1_178 ec98938_7285_1_159 Bool.false Bool.true (ec98938_7285_1_781 s M ec98938_7285_1_167 Bool.false (nat_lit 1) (ec98938_7285_1_779 s M (ec98938_7285_1_771 s M) (ec98938_7285_1_772 s M) ec98938_7285_1_117 ec98938_7285_1_122 (ec98938_7285_1_784 s M ec98938_7285_1_20 (ec98938_7285_1_771 s M) (ec98938_7285_1_778 s M) (ec98938_7285_1_773 s M)) (ec98938_7285_1_789 s M ec98938_7285_1_45 (ec98938_7285_1_772 s M) (ec98938_7285_1_783 s M) (ec98938_7285_1_777 s M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul_s845 s (ec98938_7285_1_110 M)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 (ec98938_7285_1_774 s M) (ec98938_7285_1_785 s M) (ec98938_7285_1_780 s M) ec98938_7285_1_130 ec98938_7285_1_87 (ec98938_7285_1_788 s M (ec98938_7285_1_772 s M) ec98938_7285_1_123 (nat_lit 2) (ec98938_7285_1_784 s M ec98938_7285_1_45 (ec98938_7285_1_772 s M) (ec98938_7285_1_783 s M) (ec98938_7285_1_777 s M))) (ec98938_7285_1_775 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s845 (ec98938_7285_1_780 s M) (ec98938_7285_1_785 s M) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec98938_7285_1_780 s M) (ec98938_7285_1_785 s M)) (ec98938_7285_1_213 s M) (ec98938_7285_1_242 s M) (ec98938_7285_1_770 s M (ec98938_7285_1_772 s M) (ec98938_7285_1_782 s M)) (ec98938_7285_1_735 s M R B (ec98938_7285_1_767 s M R hs hM B (ec98938_7285_1_764 s M R hs hM hR B (ec98938_7285_1_750 s M R hs hM hR B (ec98938_7285_1_668 s M R hs hM hR B hB (ec98938_7285_1_641 s M R B (ec98938_7285_1_791 s M R hs hM hR B hB h)))))))))))))))))))) ((by decide +kernel))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

theorem solution : type_of% @OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7285_1_792_s845_oai := @OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7285_1_792_s845_oai
