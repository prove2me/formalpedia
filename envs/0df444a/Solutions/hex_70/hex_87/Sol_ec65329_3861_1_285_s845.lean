-- Prove2me | solution 1 for ec65329_3861_1_285_s845
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T06:32:35.475299+00:00
-- url     : https://prove2.me/submissions/881a7536-3f8a-4033-a48b-e4c35808bda3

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
import Definitions.hex_b3.hex_2f.Def_OAIQ845VU018
import Theorems.hex_55.hex_93.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s845
import Theorems.hex_4a.hex_b1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s845
import Theorems.hex_e3.hex_4e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s845
import Theorems.hex_b9.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s845
import Theorems.hex_a6.hex_fa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s845
import Theorems.hex_63.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s845
import Theorems.hex_e6.hex_37.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_s845
import Theorems.hex_96.hex_8a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s845
import Theorems.hex_b5.hex_08.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s845
import Theorems.hex_9f.hex_a4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s845
import Theorems.hex_67.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_s845
import Theorems.hex_a0.hex_00.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_s845
import Theorems.hex_db.hex_76.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s845
import Theorems.hex_c7.hex_a1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s845
import Theorems.hex_7f.hex_40.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s845

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_Existence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Proof of the encoding lemma

Choosing the degrees and estimating the costs.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open NumberField Real OAI.NumberTheory.Transcendence.PolyAction

variable {ℓ s : ℕ}

theorem _root_.ec65329_3861_1_228 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec65329_3861_1_20 ec65329_3861_1_214 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec65329_3861_1_20 ec65329_3861_1_214) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3861_1_20 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 404) ec65329_3861_1_20 ec65329_3861_1_214

theorem _root_.ec65329_3861_1_229 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec65329_3861_1_20 ec65329_3861_1_214 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec65329_3861_1_20 ec65329_3861_1_214) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3861_1_20 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 404) ec65329_3861_1_20 ec65329_3861_1_214

theorem _root_.ec65329_3861_1_231 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec65329_3861_1_20 ec65329_3861_1_214 ec65329_3861_1_20 ec65329_3861_1_214 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 404) ec65329_3861_1_20 ec65329_3861_1_214

theorem _root_.ec65329_3861_1_275 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec65329_3861_1_20 ec65329_3861_1_214 ec65329_3861_1_1 ec65329_3861_1_120 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 404) ec65329_3861_1_20 ec65329_3861_1_214 ec65329_3861_1_1 ec65329_3861_1_180 ec65329_3861_1_120 ec65329_3861_1_231

theorem _root_.ec65329_3861_1_285_s845_oai :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3861_1_180 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 404) ec65329_3861_1_20 ec65329_3861_1_214 (Nat.add ec65329_3861_1_129 ec65329_3861_1_181) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3861_1_180 (nat_lit 0) (ec65329_3861_1_34 ec65329_3861_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 ec65329_3861_1_230) (ec65329_3861_1_228 ec65329_3861_1_1 ec65329_3861_1_180 ec65329_3861_1_120 ec65329_3861_1_231) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 ec65329_3861_1_230 ec65329_3861_1_129 ec65329_3861_1_181 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 ec65329_3861_1_230 ec65329_3861_1_64 Bool.true (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 ec65329_3861_1_230 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3861_1_29 (nat_lit 0) ec65329_3861_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 ec65329_3861_1_230) (ec65329_3861_1_229 (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec65329_3861_1_275) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 ec65329_3861_1_230 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec65329_3861_1_29) ec65329_3861_1_180 ec65329_3861_1_66 ec65329_3861_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec65329_3861_1_230 ec65329_3861_1_29 ec65329_3861_1_42 (nat_lit 100) (ec65329_3861_1_228 (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec65329_3861_1_275)) (ec65329_3861_1_229 ec65329_3861_1_1 ec65329_3861_1_180 ec65329_3861_1_120 ec65329_3861_1_231) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 ec65329_3861_1_180 ec65329_3861_1_29 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 100)))))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

theorem solution : type_of% @ec65329_3861_1_285_s845_oai := @ec65329_3861_1_285_s845_oai
