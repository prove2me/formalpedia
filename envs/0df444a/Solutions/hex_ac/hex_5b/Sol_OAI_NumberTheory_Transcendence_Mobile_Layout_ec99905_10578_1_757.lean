-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10578_1_757
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:48:04.339255+00:00
-- url     : https://prove2.me/submissions/ecd340bc-6094-40ce-a5b5-f5cc7f128081

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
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
import Mathlib.Data.Real.Basic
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
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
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
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_9b.hex_0b.Def_OAIQ840LP009
import Definitions.hex_d5.hex_7e.Def_OAIQ840LP012
import Theorems.hex_60.hex_8b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLe
import Theorems.hex_42.hex_fc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt
import Theorems.hex_37.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe
import Theorems.hex_46.hex_87.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM
import Theorems.hex_92.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP
import Theorems.hex_4b.hex_2d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM
import Theorems.hex_de.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP
import Theorems.hex_d5.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE
import Theorems.hex_c7.hex_a6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT
import Theorems.hex_7b.hex_0a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish
import Theorems.hex_a6.hex_ca.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full
import Theorems.hex_33.hex_46.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul
import Theorems.hex_be.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_negM
import Theorems.hex_8e.hex_43.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq
import Theorems.hex_4d.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev
import Theorems.hex_74.hex_30.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE
import Theorems.hex_f8.hex_41.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT
import Theorems.hex_d8.hex_70.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM
import Theorems.hex_a3.hex_d2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP
import Theorems.hex_b5.hex_dd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum
import Theorems.hex_43.hex_a9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail
import Theorems.hex_59.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM
import Theorems.hex_cc.hex_39.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP
import Theorems.hex_4c.hex_a2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe
import Theorems.hex_76.hex_22.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe
import Theorems.hex_05.hex_5e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe
import Theorems.hex_80.hex_4f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLt
import Theorems.hex_39.hex_b6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken
import Theorems.hex_aa.hex_6f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2
import Theorems.hex_94.hex_cc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower
import Theorems.hex_98.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct
import Theorems.hex_15.hex_1d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_chargeInv
import Theorems.hex_fc.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose
import Theorems.hex_dd.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left
import Theorems.hex_72.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_30.hex_1b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_ratioLe
import Theorems.hex_fc.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_right
import Theorems.hex_a2.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear
import Theorems.hex_ce.hex_47.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule
import Theorems.hex_1b.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe
import Theorems.hex_2e.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLt
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_10.hex_80.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule
import Theorems.hex_21.hex_b4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules
import Theorems.hex_73.hex_f9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_b6.hex_21.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_add
import Theorems.hex_36.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_mul
import Theorems.hex_29.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules
import Theorems.hex_b2.hex_ee.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_neg_rule
import Theorems.hex_f9.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_43.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven
import Theorems.hex_83.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules
import Theorems.hex_48.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_le
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_28.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS
import Theorems.hex_7d.hex_26.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_e4.hex_c8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe
import Theorems.hex_ec.hex_55.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_skipGuard
import Theorems.hex_1b.hex_15.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_splitGuard
import Theorems.hex_d1.hex_c7.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_bScale
import Theorems.hex_26.hex_af.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable (e : Layout) [Big e]

private theorem ec99905_2041_1_358 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_2639_1_569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)

private theorem ec99905_2639_1_570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2639_1_279 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)

private theorem ec99905_2639_1_571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_279 (ec99905_2639_1_565 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)

private theorem ec99905_2639_1_572 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1425961000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1425961000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1425961000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_279 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)

private theorem ec99905_2639_1_573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_2639_1_568 e m)

private theorem ec99905_2639_1_576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_2639_1_568 e m)

private theorem ec99905_2639_1_577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2639_1_568 e m)

private theorem ec99905_2639_1_587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) ec99905_2639_1_252 ec99905_2639_1_317 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2639_1_568 e m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2639_1_252) (Nat.mul n ec99905_2639_1_317) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_577 e m ec99905_2639_1_252 ec99905_2639_1_317

private theorem ec99905_2639_1_601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_270 (ec99905_2639_1_564 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_270 (ec99905_2639_1_265 e) (ec99905_2639_1_564 e m) (ec99905_2639_1_571 e m)

private theorem ec99905_2639_1_604 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_248 (ec99905_2639_1_548 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_248 (ec99905_2639_1_240 e) (ec99905_2639_1_548 e m) (ec99905_2639_1_601 e m)

private theorem ec99905_2639_1_607 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_236 (ec99905_2639_1_544 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_236 ec99905_2639_1_232 (ec99905_2639_1_544 e m) (ec99905_2639_1_604 e m)

private theorem ec99905_2639_1_609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_228 (ec99905_2639_1_539 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_228 (ec99905_2639_1_142 e) (ec99905_2639_1_539 e m) (ec99905_2639_1_607 e m)

private theorem ec99905_2639_1_610 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_217 (ec99905_2639_1_531 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_217 ec99905_2639_1_257 (ec99905_2639_1_531 e m) (ec99905_2639_1_609 e m)

private theorem ec99905_2639_1_611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_196 (ec99905_2639_1_477 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_196 (ec99905_2639_1_251 e m) (ec99905_2639_1_477 e m) (ec99905_2639_1_610 e m)

private theorem ec99905_2639_1_612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_153 (ec99905_2639_1_449 e m) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_153 (ec99905_2639_1_277 e) (ec99905_2639_1_449 e m) (ec99905_2639_1_611 e m)

private theorem ec99905_2639_1_613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_131 (ec99905_2639_1_424 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_131 (ec99905_2639_1_53 m) (ec99905_2639_1_424 e) (ec99905_2639_1_612 e m)

private theorem ec99905_2639_1_614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_70 ec99905_2639_1_379 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_70 (ec99905_2639_1_88 e) ec99905_2639_1_379 (ec99905_2639_1_613 e m)

private theorem ec99905_2639_1_616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m)) ec99905_2639_1_252 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2639_1_279 ec99905_2639_1_45) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_572 e m ec99905_2639_1_45 ec99905_2639_1_252 ec99905_2639_1_245 (ec99905_2639_1_614 e m)

private theorem ec99905_2639_1_617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1425961000) ec99905_2639_1_279 (ec99905_2639_1_565 e m) ec99905_2639_1_45 ec99905_2639_1_245 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_569 e m ec99905_2639_1_45 ec99905_2639_1_252 ec99905_2639_1_245 (ec99905_2639_1_614 e m)

private theorem ec99905_2639_1_634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_2639_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_2639_1_252) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_315 ec99905_2639_1_325) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_576 e m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_2639_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_2639_1_252) ec99905_2639_1_315 ec99905_2639_1_325 (ec99905_2639_1_573 e m ec99905_2639_1_25 ec99905_2639_1_301 (nat_lit 256) (ec99905_2639_1_570 e m ec99905_2639_1_0 ec99905_2639_1_25 ec99905_2639_1_170 (ec99905_2639_1_617 e m))) (ec99905_2639_1_587 e m (nat_lit 406) (ec99905_2639_1_616 e m))

private theorem ec99905_2639_1_635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2639_1_568 e m) (Nat.add ec99905_2639_1_315 ec99905_2639_1_325) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (m : Nat) ↦ ec99905_2639_1_634 e m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_3645_1_20 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.large e ec_h0

private theorem ec99905_3645_1_276 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_3645_1_263)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_3645_1_263)) ec99905_3645_1_263) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec99905_3645_1_263

private theorem ec99905_3645_1_277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec99905_3645_1_102 (ec99905_3645_1_62 e)) (ec99905_3645_1_62 e) Bool.false (nat_lit 5) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_3645_1_102 (ec99905_3645_1_62 e) Bool.false (nat_lit 5) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 5))

private theorem ec99905_3645_1_279 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_3645_1_263) :=
  ec99905_3645_1_276.1

private theorem ec99905_3645_1_492 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_62 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_274 (ec99905_3645_1_62 e) ec99905_3645_1_279 (ec99905_3645_1_20 e ec_h0)

private theorem ec99905_3645_1_768 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2525680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2525680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)

private theorem ec99905_3645_1_769 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2525680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2525680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_321 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)

private theorem ec99905_3645_1_773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_321 (ec99905_3645_1_766 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)

private theorem ec99905_3645_1_775 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2525680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2525680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_321 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)

private theorem ec99905_3645_1_778 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_3645_1_772 e)

private theorem ec99905_3645_1_788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_3645_1_772 e)

private theorem ec99905_3645_1_820 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_285 (ec99905_3645_1_746 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_285 (ec99905_3645_1_585 e) (ec99905_3645_1_746 e) (ec99905_3645_1_773 e)

private theorem ec99905_3645_1_824 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_265 (ec99905_3645_1_738 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_265 (ec99905_3645_1_170 e) (ec99905_3645_1_738 e) (ec99905_3645_1_820 e)

private theorem ec99905_3645_1_828 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_255 (ec99905_3645_1_733 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_255 ec99905_3645_1_263 (ec99905_3645_1_733 e) (ec99905_3645_1_824 e)

private theorem ec99905_3645_1_833 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_240 (ec99905_3645_1_696 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_240 (ec99905_3645_1_637 e) (ec99905_3645_1_696 e) (ec99905_3645_1_828 e)

private theorem ec99905_3645_1_836 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_230 (ec99905_3645_1_683 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_230 ec99905_3645_1_296 (ec99905_3645_1_683 e) (ec99905_3645_1_833 e)

private theorem ec99905_3645_1_840 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_208 (ec99905_3645_1_670 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_208 (ec99905_3645_1_103 e) (ec99905_3645_1_670 e) (ec99905_3645_1_836 e)

private theorem ec99905_3645_1_841 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)) (ec99905_3645_1_103 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_321 ec99905_3645_1_208) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_775 e ec99905_3645_1_208 (ec99905_3645_1_103 e) (ec99905_3645_1_670 e) (ec99905_3645_1_836 e)

private theorem ec99905_3645_1_845 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_120 (ec99905_3645_1_589 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_120 ec99905_3645_1_282 (ec99905_3645_1_589 e) (ec99905_3645_1_840 e)

private theorem ec99905_3645_1_848 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_87 (ec99905_3645_1_486 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_87 (ec99905_3645_1_344 e) (ec99905_3645_1_486 e) (ec99905_3645_1_845 e)

private theorem ec99905_3645_1_851 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_39 (ec99905_3645_1_440 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_39 ec99905_3645_1_28 (ec99905_3645_1_440 e) (ec99905_3645_1_848 e)

private theorem ec99905_3645_1_855 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_24 (ec99905_3645_1_361 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_24 ec99905_3645_1_55 (ec99905_3645_1_361 e) (ec99905_3645_1_851 e)

private theorem ec99905_3645_1_899 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_103 e) ec99905_3645_1_28) (Nat.add ec99905_3645_1_404 ec99905_3645_1_369) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_788 e (ec99905_3645_1_103 e) ec99905_3645_1_28 ec99905_3645_1_404 ec99905_3645_1_369 (ec99905_3645_1_841 e) (ec99905_3645_1_775 e ec99905_3645_1_39 ec99905_3645_1_28 (ec99905_3645_1_440 e) (ec99905_3645_1_848 e))

private theorem ec99905_3645_1_952 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_3645_1_310 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_103 e) ec99905_3645_1_28) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_340 ec99905_3645_1_526) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_778 e (ec99905_3645_1_310 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_103 e) ec99905_3645_1_28) ec99905_3645_1_340 ec99905_3645_1_526 (ec99905_3645_1_769 e (nat_lit 1) (ec99905_3645_1_310 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2525680)) (ec99905_3645_1_855 e)) (ec99905_3645_1_899 e)

private theorem ec99905_3645_1_953 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_340 ec99905_3645_1_526) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_952 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_3645_1_290 e) (ec99905_3645_1_62 e) Bool.false (nat_lit 5) (nat_lit 1) (ec99905_3645_1_277 e) ((by decide +kernel))).1 (ec99905_3645_1_492 e ec_h0))

/-! ## Rank losses -/

private theorem ec99905_8209_1_1 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.large e ec_h0

private theorem ec99905_8209_1_85 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec99905_8209_1_87 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec99905_8209_1_85 (nat_lit 64)

private theorem ec99905_8209_1_99 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_8209_1_63 e))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_8209_1_63 e)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec99905_8209_1_63 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_8209_1_63 e)

private theorem ec99905_8209_1_101 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_8209_1_63 e)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec99905_8209_1_63 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8209_1_99 e).2

private theorem ec99905_8209_1_103 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_56) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec99905_8209_1_56

private theorem ec99905_8209_1_105 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec99905_8209_1_69) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_8209_1_69 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_8209_1_69 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 20) ec99905_8209_1_69 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_8209_1_69 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec99905_8209_1_69

private theorem ec99905_8209_1_108 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_56) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec99905_8209_1_56 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec99905_8209_1_56

private theorem ec99905_8209_1_112 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_56), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 s ec99905_8209_1_56 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec99905_8209_1_56

private theorem ec99905_8209_1_113 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec99905_8209_1_69) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_8209_1_69 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_8209_1_69 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec99905_8209_1_69

private theorem ec99905_8209_1_115 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_56) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_56 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec99905_8209_1_56

private theorem ec99905_8209_1_124 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec99905_8209_1_69) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_8209_1_69 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_8209_1_69 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec99905_8209_1_69

private theorem ec99905_8209_1_126 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_56) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_56 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec99905_8209_1_56

private theorem ec99905_8209_1_134 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec99905_8209_1_69), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_8209_1_69 s ec99905_8209_1_69 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec99905_8209_1_69

private theorem ec99905_8209_1_144 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec99905_8209_1_69) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_8209_1_69 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_8209_1_69 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec99905_8209_1_69

private theorem ec99905_8209_1_168 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_98 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_98 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_98 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_98 e) → @LE.le Real Real.instLE (ec99905_8209_1_98 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_8209_1_98 e)

private theorem ec99905_8209_1_185 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_140) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_140 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec99905_8209_1_140

private theorem ec99905_8209_1_196 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_140) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_140 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec99905_8209_1_140

private theorem ec99905_8209_1_206 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_140) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec99905_8209_1_140

private theorem ec99905_8209_1_208 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_140) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec99905_8209_1_140 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec99905_8209_1_140

private theorem ec99905_8209_1_225 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_8209_1_162 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_8209_1_162 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec99905_8209_1_162

private theorem ec99905_8209_1_231 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_140), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 s ec99905_8209_1_140 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec99905_8209_1_140

private theorem ec99905_8209_1_283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec99905_8209_1_78 (ec99905_8209_1_63 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec99905_8209_1_78) (@Nat.cast Real Real.instNatCast (ec99905_8209_1_63 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec99905_8209_1_78 (ec99905_8209_1_63 e)

private theorem ec99905_8209_1_304 :
    @LE.le Real Real.instLE ec99905_8209_1_151 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec99905_8209_1_151 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec99905_8209_1_376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_98 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_59)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_59)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8209_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_98 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_98 e) → @LE.le Real Real.instLE (ec99905_8209_1_98 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_59) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8209_1_168 e ec99905_8209_1_59 ((by decide +kernel))).2

private theorem ec99905_8209_1_377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_98 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_58)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_58)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8209_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_98 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_98 e) → @LE.le Real Real.instLE (ec99905_8209_1_98 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_58) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8209_1_168 e ec99905_8209_1_58 ((by decide +kernel))).2

private theorem ec99905_8209_1_378 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_98 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_60)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_60)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8209_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_98 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_98 e) → @LE.le Real Real.instLE (ec99905_8209_1_98 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_60) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8209_1_168 e ec99905_8209_1_60 ((by decide +kernel))).2

private theorem ec99905_8209_1_401 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_58)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8209_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_98 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8209_1_377 e).2.1

private theorem ec99905_8209_1_402 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_59)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8209_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_98 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8209_1_376 e).2.1

private theorem ec99905_8209_1_403 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_60)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8209_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_98 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8209_1_378 e).2.1

private theorem ec99905_8209_1_438 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_8209_1_424)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_8209_1_424)) ec99905_8209_1_424) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec99905_8209_1_424

private theorem ec99905_8209_1_443 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_8209_1_424)) ec99905_8209_1_424 :=
  ec99905_8209_1_438.2

private theorem ec99905_8209_1_444 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_8209_1_424) :=
  ec99905_8209_1_438.1

private theorem ec99905_8209_1_490 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec99905_8209_1_389 e) ec99905_8209_1_68)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec99905_8209_1_389 e)) (@Nat.cast Real Real.instNatCast ec99905_8209_1_68)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec99905_8209_1_389 e) ec99905_8209_1_68

private theorem ec99905_8209_1_521 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Neg.neg Real Real.instNeg (ec99905_8209_1_489 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_489 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec99905_8209_1_489 e)

private theorem ec99905_8209_1_525 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (b : Real), (@LE.le Real Real.instLE (ec99905_8209_1_489 e) b → False) → @LT.lt Real Real.instLT b (ec99905_8209_1_489 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_8209_1_489 e)

private theorem ec99905_8209_1_532 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_8209_1_145) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 4) ec99905_8209_1_86)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_8209_1_145 ec99905_8209_1_86 Bool.false (nat_lit 4) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_8209_1_68)

private theorem ec99905_8209_1_572 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec99905_8209_1_148 (ec99905_8209_1_171 e)) (ec99905_8209_1_171 e) Bool.false (nat_lit 6) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_8209_1_148 (ec99905_8209_1_171 e) Bool.false (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_8209_1_78)

private theorem ec99905_8209_1_584 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_8209_1_575 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_8209_1_575 e))) (ec99905_8209_1_575 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_8209_1_575 e)

private theorem ec99905_8209_1_595 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_8209_1_575 e))) (ec99905_8209_1_575 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8209_1_584 e).2

private theorem ec99905_8209_1_605 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec99905_8209_1_489 e)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec99905_8209_1_489 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_8209_1_489 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 4) y) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_85 (nat_lit 4) (ec99905_8209_1_489 e)

private theorem ec99905_8209_1_616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec99905_8209_1_489 e)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec99905_8209_1_489 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_8209_1_489 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 3) y) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_85 (nat_lit 3) (ec99905_8209_1_489 e)

private theorem ec99905_8209_1_624 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_8209_1_69 ec99905_8209_1_530 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_8209_1_69 ec99905_8209_1_530) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_69 d) :=
  ec99905_8209_1_144 ec99905_8209_1_530

private theorem ec99905_8209_1_625 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_8209_1_411) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec99905_8209_1_86)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_8209_1_411 ec99905_8209_1_86 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec99905_8209_1_626 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_8209_1_69 ec99905_8209_1_530 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_8209_1_69 ec99905_8209_1_530) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_69 d) :=
  ec99905_8209_1_113 ec99905_8209_1_530

private theorem ec99905_8209_1_635 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_8209_1_424) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec99905_8209_1_86)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_8209_1_424 ec99905_8209_1_86 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))

private theorem ec99905_8209_1_637 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_8209_1_69 ec99905_8209_1_530 ec99905_8209_1_69 ec99905_8209_1_530 :=
  ec99905_8209_1_134 ec99905_8209_1_530

private theorem ec99905_8209_1_651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_480 e) ec99905_8209_1_82)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8209_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_480 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_8209_1_480 e) ec99905_8209_1_82 ((by decide +kernel))).2.2.1

private theorem ec99905_8209_1_675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_8209_1_673 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_8209_1_673 e))) (ec99905_8209_1_673 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_8209_1_673 e)

private theorem ec99905_8209_1_681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_8209_1_673 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8209_1_675 e).1

private theorem ec99905_8209_1_682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_8209_1_673 e))) (ec99905_8209_1_673 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8209_1_675 e).2

private theorem ec99905_8209_1_688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Neg.neg Real Real.instNeg (ec99905_8209_1_683 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_683 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec99905_8209_1_683 e)

private theorem ec99905_8209_1_705 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 ec99905_8209_1_662 ec99905_8209_1_56 ec99905_8209_1_662 :=
  ec99905_8209_1_112 ec99905_8209_1_662

private theorem ec99905_8209_1_708 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 ec99905_8209_1_662 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56 ec99905_8209_1_662) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_56 d) :=
  ec99905_8209_1_115 ec99905_8209_1_662

private theorem ec99905_8209_1_709 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec99905_8209_1_77 ec99905_8209_1_659 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec99905_8209_1_77 ec99905_8209_1_659) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404) ec99905_8209_1_77 ec99905_8209_1_659

private theorem ec99905_8209_1_710 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 ec99905_8209_1_662 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56 ec99905_8209_1_662) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_56 d) :=
  ec99905_8209_1_126 ec99905_8209_1_662

private theorem ec99905_8209_1_711 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec99905_8209_1_77 ec99905_8209_1_659 ec99905_8209_1_77 ec99905_8209_1_659 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404) ec99905_8209_1_77 ec99905_8209_1_659

private theorem ec99905_8209_1_712 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec99905_8209_1_77 ec99905_8209_1_659 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec99905_8209_1_77 ec99905_8209_1_659) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404) ec99905_8209_1_77 ec99905_8209_1_659

private theorem ec99905_8209_1_720 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670

private theorem ec99905_8209_1_721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_8209_1_716 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_8209_1_716 e))) (ec99905_8209_1_716 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_8209_1_716 e)

private theorem ec99905_8209_1_723 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670 ec99905_8209_1_74 ec99905_8209_1_670 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670

private theorem ec99905_8209_1_726 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670

private theorem ec99905_8209_1_728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_8209_1_716 e))) (ec99905_8209_1_716 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8209_1_721 e).2

private theorem ec99905_8209_1_729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_8209_1_716 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8209_1_721 e).1

private theorem ec99905_8209_1_731 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8209_1_722 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8209_1_722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99905_8209_1_722

private theorem ec99905_8209_1_736 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8209_1_722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8209_1_722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_8209_1_722

private theorem ec99905_8209_1_748 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec99905_8209_1_54 (ec99905_8209_1_696 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec99905_8209_1_54 (ec99905_8209_1_696 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_54 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 28) ec99905_8209_1_54 (ec99905_8209_1_696 e)

private theorem ec99905_8209_1_754 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec99905_8209_1_54 (ec99905_8209_1_696 e) ec99905_8209_1_54 (ec99905_8209_1_696 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 28) ec99905_8209_1_54 (ec99905_8209_1_696 e)

private theorem ec99905_8209_1_755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec99905_8209_1_54 (ec99905_8209_1_696 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec99905_8209_1_54 (ec99905_8209_1_696 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_54 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 28) ec99905_8209_1_54 (ec99905_8209_1_696 e)

private theorem ec99905_8209_1_757 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_750 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8209_1_750 e)

private theorem ec99905_8209_1_766 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_750 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_750 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_750 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8209_1_750 e)

private theorem ec99905_8209_1_768 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_750 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_8209_1_750 e)

private theorem ec99905_8209_1_776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_8209_1_762 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_8209_1_762 e))) (ec99905_8209_1_762 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_8209_1_762 e)

private theorem ec99905_8209_1_778 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_8209_1_762 e))) (ec99905_8209_1_762 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8209_1_776 e).2

private theorem ec99905_8209_1_795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8209_1_439) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_98 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_8209_1_439 (ec99905_8209_1_98 e) (ec99905_8209_1_1 e ec_h0) ec99905_8209_1_444

private theorem ec99905_8209_1_796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_98 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_439 (ec99905_8209_1_98 e) ec99905_8209_1_444 (ec99905_8209_1_1 e ec_h0)

private theorem ec99905_8209_1_851 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_8209_1_678 e) ec99905_8209_1_411) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_678 e) ec99905_8209_1_411) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_8209_1_678 e) ec99905_8209_1_411

private theorem ec99905_8209_1_861 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_8209_1_481 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 6) (ec99905_8209_1_171 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_8209_1_481 e) (ec99905_8209_1_171 e) Bool.false (nat_lit 6) (nat_lit 0) (ec99905_8209_1_572 e)

private theorem ec99905_8209_1_864 :
    @LE.le Real Real.instLE ec99905_8209_1_424 ec99905_8209_1_478 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_8209_1_478 ec99905_8209_1_424 ec99905_8209_1_443

private theorem ec99905_8209_1_877 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e) ec99905_8209_1_106 (ec99905_8209_1_828 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e)

private theorem ec99905_8209_1_878 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e)

private theorem ec99905_8209_1_879 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_106 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e)

private theorem ec99905_8209_1_880 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e)

private theorem ec99905_8209_1_881 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_106 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e)

private theorem ec99905_8209_1_886 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_123 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e)

private theorem ec99905_8209_1_887 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_123 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e)

private theorem ec99905_8209_1_892 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) ec99905_8209_1_123 (ec99905_8209_1_830 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e)

private theorem ec99905_8209_1_893 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_883 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_883 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8209_1_883 e)

private theorem ec99905_8209_1_894 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_889 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_889 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8209_1_889 e)

private theorem ec99905_8209_1_910 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8209_1_378 e).1 (ec99905_8209_1_796 e ec_h0)

private theorem ec99905_8209_1_930 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 (ec99905_8209_1_882 e) ec99905_8209_1_56 (ec99905_8209_1_882 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_112 (ec99905_8209_1_882 e)

private theorem ec99905_8209_1_932 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 (ec99905_8209_1_882 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56 (ec99905_8209_1_882 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_56 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_115 (ec99905_8209_1_882 e)

private theorem ec99905_8209_1_934 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 (ec99905_8209_1_882 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56 (ec99905_8209_1_882 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_56 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_126 (ec99905_8209_1_882 e)

private theorem ec99905_8209_1_959 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52690948) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52690948) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52690948) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e)

private theorem ec99905_8209_1_960 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52690948) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52690948) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52690948) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_135 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e)

private theorem ec99905_8209_1_961 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e) ec99905_8209_1_135 (ec99905_8209_1_923 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e)

private theorem ec99905_8209_1_963 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52690948) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52690948) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52690948) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_135 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e)

private theorem ec99905_8209_1_966 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_962 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_962 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8209_1_962 e)

private theorem ec99905_8209_1_978 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_8209_1_69 ec99905_8209_1_530 ec99905_8209_1_27 ec99905_8209_1_269 :=
  ec99905_8209_1_124 ec99905_8209_1_530 ec99905_8209_1_27 ec99905_8209_1_145 ec99905_8209_1_269 ec99905_8209_1_637

private theorem ec99905_8209_1_988 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_952 e) ec99905_8209_1_140 (ec99905_8209_1_952 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_231 (ec99905_8209_1_952 e)

private theorem ec99905_8209_1_989 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_952 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_952 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_140 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_196 (ec99905_8209_1_952 e)

private theorem ec99905_8209_1_991 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_952 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_952 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_206 (ec99905_8209_1_952 e)

private theorem ec99905_8209_1_992 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_952 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_952 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_140 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_185 (ec99905_8209_1_952 e)

private theorem ec99905_8209_1_1001 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_994 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8209_1_994 e)

private theorem ec99905_8209_1_1003 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_994 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_994 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_994 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8209_1_994 e)

private theorem ec99905_8209_1_1010 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6322187665416) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322187665416) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6322187665416) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e)

private theorem ec99905_8209_1_1011 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8209_1_885 e) ec99905_8209_1_427) (ec99905_8209_1_885 e) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec99905_8209_1_885 e) ec99905_8209_1_427 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))

private theorem ec99905_8209_1_1012 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e) ec99905_8209_1_143 (ec99905_8209_1_965 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e)

private theorem ec99905_8209_1_1014 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6322187665416) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322187665416) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6322187665416) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_143 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e)

private theorem ec99905_8209_1_1015 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6322187665416) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322187665416) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6322187665416) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_143 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e)

private theorem ec99905_8209_1_1018 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1013 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1013 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1013 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8209_1_1013 e)

private theorem ec99905_8209_1_1023 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1013 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1013 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1013 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8209_1_1013 e)

private theorem ec99905_8209_1_1026 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96469004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96469004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96469004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e)

private theorem ec99905_8209_1_1028 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96469004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96469004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96469004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_142 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e)

private theorem ec99905_8209_1_1029 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96469004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96469004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96469004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_142 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e)

private theorem ec99905_8209_1_1031 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e) ec99905_8209_1_142 (ec99905_8209_1_980 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e)

private theorem ec99905_8209_1_1039 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1027 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1027 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8209_1_1027 e)

private theorem ec99905_8209_1_1044 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_962 e) ec99905_8209_1_86 ec99905_8209_1_213 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_962 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8209_1_86) (Nat.mul n ec99905_8209_1_213) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8209_1_962 e) ec99905_8209_1_86 ec99905_8209_1_213

private theorem ec99905_8209_1_1047 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_195 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e)

private theorem ec99905_8209_1_1048 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_207 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e)

private theorem ec99905_8209_1_1049 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e)

private theorem ec99905_8209_1_1050 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e)

private theorem ec99905_8209_1_1052 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e) ec99905_8209_1_207 (ec99905_8209_1_987 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e)

private theorem ec99905_8209_1_1053 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_207 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e)

private theorem ec99905_8209_1_1055 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_195 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e)

private theorem ec99905_8209_1_1057 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e) ec99905_8209_1_195 (ec99905_8209_1_993 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e)

private theorem ec99905_8209_1_1058 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1056 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1056 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1056 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8209_1_1056 e)

private theorem ec99905_8209_1_1059 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1056 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1056 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8209_1_1056 e)

private theorem ec99905_8209_1_1060 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1056 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1056 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8209_1_1056 e)

private theorem ec99905_8209_1_1061 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1046 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1046 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8209_1_1046 e)

private theorem ec99905_8209_1_1062 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1046 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1046 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1046 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8209_1_1046 e)

private theorem ec99905_8209_1_1063 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1056 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1056 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1056 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8209_1_1056 e)

private theorem ec99905_8209_1_1064 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1056 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1056 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8209_1_1056 e)

private theorem ec99905_8209_1_1065 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1056 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1056 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1056 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8209_1_1056 e)

private theorem ec99905_8209_1_1066 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1046 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1046 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1046 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8209_1_1046 e)

private theorem ec99905_8209_1_1067 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1046 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1046 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8209_1_1046 e)

private theorem ec99905_8209_1_1068 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1046 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1046 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8209_1_1046 e)

private theorem ec99905_8209_1_1069 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1046 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1046 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1046 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8209_1_1046 e)

private theorem ec99905_8209_1_1076 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_8209_1_673 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec99905_8209_1_495 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_8209_1_673 e) (ec99905_8209_1_495 e) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_8209_1_149 (ec99905_8209_1_495 e) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))

private theorem ec99905_8209_1_1078 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec99905_8209_1_186 (ec99905_8209_1_1025 e) ec99905_8209_1_186 (ec99905_8209_1_1025 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 28) ec99905_8209_1_186 (ec99905_8209_1_1025 e)

private theorem ec99905_8209_1_1080 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec99905_8209_1_186 (ec99905_8209_1_1025 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec99905_8209_1_186 (ec99905_8209_1_1025 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_186 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 28) ec99905_8209_1_186 (ec99905_8209_1_1025 e)

private theorem ec99905_8209_1_1085 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec99905_8209_1_186 (ec99905_8209_1_1025 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec99905_8209_1_186 (ec99905_8209_1_1025 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_186 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 28) ec99905_8209_1_186 (ec99905_8209_1_1025 e)

private theorem ec99905_8209_1_1086 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec99905_8209_1_186 (ec99905_8209_1_1025 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec99905_8209_1_186 (ec99905_8209_1_1025 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 28) ec99905_8209_1_186 (ec99905_8209_1_1025 e)

private theorem ec99905_8209_1_1089 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1084 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1084 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1084 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8209_1_1084 e)

private theorem ec99905_8209_1_1090 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1084 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1084 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1084 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8209_1_1084 e)

private theorem ec99905_8209_1_1111 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6322192121860) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322192121860) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6322192121860) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e)

private theorem ec99905_8209_1_1112 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e) ec99905_8209_1_125 (ec99905_8209_1_1083 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e)

private theorem ec99905_8209_1_1114 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6322192121860) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322192121860) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6322192121860) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_125 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e)

private theorem ec99905_8209_1_1115 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6322192121860) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322192121860) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6322192121860) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_125 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e)

private theorem ec99905_8209_1_1117 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8209_1_1116 e)

private theorem ec99905_8209_1_1121 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1116 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1116 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8209_1_1116 e)

private theorem ec99905_8209_1_1129 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 ec99905_8209_1_662 ec99905_8209_1_22 ec99905_8209_1_288 :=
  ec99905_8209_1_103 ec99905_8209_1_662 ec99905_8209_1_22 ec99905_8209_1_411 ec99905_8209_1_288 ec99905_8209_1_705

private theorem ec99905_8209_1_1130 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec99905_8209_1_77 ec99905_8209_1_659 ec99905_8209_1_10 ec99905_8209_1_262 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404) ec99905_8209_1_77 ec99905_8209_1_659 ec99905_8209_1_10 ec99905_8209_1_424 ec99905_8209_1_262 ec99905_8209_1_711

private theorem ec99905_8209_1_1137 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_678 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_678 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_8209_1_678 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_678 e) (ec99905_8209_1_681 e))

private theorem ec99905_8209_1_1139 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670 ec99905_8209_1_45 ec99905_8209_1_250 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670 ec99905_8209_1_45 ec99905_8209_1_446 ec99905_8209_1_250 ec99905_8209_1_723

private theorem ec99905_8209_1_1140 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_8209_1_762 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec99905_8209_1_480 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_8209_1_762 e) (ec99905_8209_1_480 e) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_8209_1_411 (ec99905_8209_1_480 e) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))

private theorem ec99905_8209_1_1148 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1116 e) ec99905_8209_1_86 ec99905_8209_1_222 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8209_1_86) (Nat.mul n ec99905_8209_1_222) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8209_1_1116 e) ec99905_8209_1_86 ec99905_8209_1_222

private theorem ec99905_8209_1_1159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec99905_8209_1_54 (ec99905_8209_1_696 e) ec99905_8209_1_18 (ec99905_8209_1_333 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 28) ec99905_8209_1_54 (ec99905_8209_1_696 e) ec99905_8209_1_18 (ec99905_8209_1_481 e) (ec99905_8209_1_333 e) (ec99905_8209_1_754 e)

private theorem ec99905_8209_1_1160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec99905_8209_1_54 (ec99905_8209_1_696 e)) (ec99905_8209_1_481 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_54 ec99905_8209_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_748 e ec99905_8209_1_18 (ec99905_8209_1_481 e) (ec99905_8209_1_333 e) (ec99905_8209_1_754 e)

private theorem ec99905_8209_1_1186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e) ec99905_8209_1_140 (ec99905_8209_1_1167 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_231 (ec99905_8209_1_1167 e)

private theorem ec99905_8209_1_1187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_104 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e)

private theorem ec99905_8209_1_1188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_206 (ec99905_8209_1_1167 e)

private theorem ec99905_8209_1_1189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_104 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e)

private theorem ec99905_8209_1_1190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e)

private theorem ec99905_8209_1_1191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_140 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_185 (ec99905_8209_1_1167 e)

private theorem ec99905_8209_1_1192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_140 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_196 (ec99905_8209_1_1167 e)

private theorem ec99905_8209_1_1193 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e) ec99905_8209_1_104 (ec99905_8209_1_1170 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e)

private theorem ec99905_8209_1_1195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1194 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1194 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1194 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8209_1_1194 e)

private theorem ec99905_8209_1_1198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1194 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8209_1_1194 e)

private theorem ec99905_8209_1_1214 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e)

private theorem ec99905_8209_1_1216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e)) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 68) ec99905_8209_1_315 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e)) k Bool.true → @LT.lt Real Real.instLT x y :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e)

private theorem ec99905_8209_1_1218 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_315 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e)

private theorem ec99905_8209_1_1219 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (ec99905_8209_1_1152 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_581 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8209_1_1152 e) (ec99905_8209_1_581 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8209_1_1152 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_8209_1_581 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8209_1_1152 e) (ec99905_8209_1_581 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_1152 e) → @LE.le Real Real.instLE (ec99905_8209_1_1152 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8209_1_1152 e) (ec99905_8209_1_581 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_581 e) → @LE.le Real Real.instLE (ec99905_8209_1_581 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8209_1_1152 e) (ec99905_8209_1_581 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8209_1_1152 e) (ec99905_8209_1_581 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8209_1_1152 e) (ec99905_8209_1_581 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_1152 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_581 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8209_1_1152 e) (ec99905_8209_1_581 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8209_1_1152 e) (ec99905_8209_1_581 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_1152 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_581 e)))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_8209_1_1152 e) (ec99905_8209_1_581 e)).2.2.2.2.2.2

private theorem ec99905_8209_1_1220 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_315 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e)

private theorem ec99905_8209_1_1221 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e) ec99905_8209_1_315 (ec99905_8209_1_1179 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e)

private theorem ec99905_8209_1_1222 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1217 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1217 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1217 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_8209_1_1217 e)

private theorem ec99905_8209_1_1223 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1217 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1217 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8209_1_1217 e)

private theorem ec99905_8209_1_1224 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1217 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1217 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8209_1_1217 e)

private theorem ec99905_8209_1_1225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1217 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1217 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1217 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8209_1_1217 e)

private theorem ec99905_8209_1_1226 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1217 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1217 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1217 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8209_1_1217 e)

private theorem ec99905_8209_1_1239 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_8209_1_69 (ec99905_8209_1_1230 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_8209_1_69 (ec99905_8209_1_1230 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_69 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_113 (ec99905_8209_1_1230 e)

private theorem ec99905_8209_1_1240 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_8209_1_69 (ec99905_8209_1_1230 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_8209_1_69 (ec99905_8209_1_1230 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_69 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_144 (ec99905_8209_1_1230 e)

private theorem ec99905_8209_1_1242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_8209_1_69 (ec99905_8209_1_1230 e) ec99905_8209_1_69 (ec99905_8209_1_1230 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_134 (ec99905_8209_1_1230 e)

private theorem ec99905_8209_1_1254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1217 e) ec99905_8209_1_441 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1217 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1217 e) (Nat.add ec99905_8209_1_441 l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1225 e ec99905_8209_1_441

private theorem ec99905_8209_1_1255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) ec99905_8209_1_66 (ec99905_8209_1_689 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_880 e ec99905_8209_1_66 (ec99905_8209_1_152 e) (ec99905_8209_1_689 e) (ec99905_8209_1_892 e)

private theorem ec99905_8209_1_1256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e) ec99905_8209_1_76 (ec99905_8209_1_527 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_878 e ec99905_8209_1_76 (ec99905_8209_1_546 e) (ec99905_8209_1_527 e) (ec99905_8209_1_877 e)

private theorem ec99905_8209_1_1273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec99905_8209_1_54 (ec99905_8209_1_696 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_171 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_54 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_755 e (nat_lit 1) (ec99905_8209_1_171 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec99905_8209_1_1159 e)

private theorem ec99905_8209_1_1277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1217 e) ec99905_8209_1_669 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1217 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1217 e) (Nat.add ec99905_8209_1_669 l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1225 e ec99905_8209_1_669

private theorem ec99905_8209_1_1285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 (ec99905_8209_1_882 e) ec99905_8209_1_22 (ec99905_8209_1_598 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_103 (ec99905_8209_1_882 e) ec99905_8209_1_22 (ec99905_8209_1_639 e) (ec99905_8209_1_598 e) (ec99905_8209_1_930 e)

private theorem ec99905_8209_1_1289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 495200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 495200) ec99905_8209_1_367 (ec99905_8209_1_1267 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 495200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 495200) ec99905_8209_1_367 (ec99905_8209_1_1267 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_367 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 495200) ec99905_8209_1_367 (ec99905_8209_1_1267 e)

private theorem ec99905_8209_1_1290 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 485000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 485000) ec99905_8209_1_360 (ec99905_8209_1_1270 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 485000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 485000) ec99905_8209_1_360 (ec99905_8209_1_1270 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_360 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 485000) ec99905_8209_1_360 (ec99905_8209_1_1270 e)

private theorem ec99905_8209_1_1291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 485000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 485000) ec99905_8209_1_360 (ec99905_8209_1_1270 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 485000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 485000) ec99905_8209_1_360 (ec99905_8209_1_1270 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 485000) ec99905_8209_1_360 (ec99905_8209_1_1270 e)

private theorem ec99905_8209_1_1294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 485000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 485000) ec99905_8209_1_360 (ec99905_8209_1_1270 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 485000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 485000) ec99905_8209_1_360 (ec99905_8209_1_1270 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_360 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 485000) ec99905_8209_1_360 (ec99905_8209_1_1270 e)

private theorem ec99905_8209_1_1295 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980400) ec99905_8209_1_363 (ec99905_8209_1_1268 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980400) ec99905_8209_1_363 (ec99905_8209_1_1268 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_363 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1980400) ec99905_8209_1_363 (ec99905_8209_1_1268 e)

private theorem ec99905_8209_1_1296 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980400) ec99905_8209_1_363 (ec99905_8209_1_1268 e) ec99905_8209_1_363 (ec99905_8209_1_1268 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1980400) ec99905_8209_1_363 (ec99905_8209_1_1268 e)

private theorem ec99905_8209_1_1297 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 495200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 495200) ec99905_8209_1_367 (ec99905_8209_1_1267 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 495200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 495200) ec99905_8209_1_367 (ec99905_8209_1_1267 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_367 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 495200) ec99905_8209_1_367 (ec99905_8209_1_1267 e)

private theorem ec99905_8209_1_1298 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 485000) ec99905_8209_1_360 (ec99905_8209_1_1270 e) ec99905_8209_1_360 (ec99905_8209_1_1270 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 485000) ec99905_8209_1_360 (ec99905_8209_1_1270 e)

private theorem ec99905_8209_1_1299 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980400) ec99905_8209_1_363 (ec99905_8209_1_1268 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980400) ec99905_8209_1_363 (ec99905_8209_1_1268 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_363 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1980400) ec99905_8209_1_363 (ec99905_8209_1_1268 e)

private theorem ec99905_8209_1_1300 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980400) ec99905_8209_1_363 (ec99905_8209_1_1268 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980400) ec99905_8209_1_363 (ec99905_8209_1_1268 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1980400) ec99905_8209_1_363 (ec99905_8209_1_1268 e)

private theorem ec99905_8209_1_1302 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 495200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 495200) ec99905_8209_1_367 (ec99905_8209_1_1267 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 495200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 495200) ec99905_8209_1_367 (ec99905_8209_1_1267 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 495200) ec99905_8209_1_367 (ec99905_8209_1_1267 e)

private theorem ec99905_8209_1_1303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 495200) ec99905_8209_1_367 (ec99905_8209_1_1267 e) ec99905_8209_1_367 (ec99905_8209_1_1267 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 495200) ec99905_8209_1_367 (ec99905_8209_1_1267 e)

private theorem ec99905_8209_1_1304 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1292 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1292 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1292 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_8209_1_1292 e)

private theorem ec99905_8209_1_1305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1287 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1287 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1287 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8209_1_1287 e)

private theorem ec99905_8209_1_1306 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1301 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1301 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8209_1_1301 e)

private theorem ec99905_8209_1_1307 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1301 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1301 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1301 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8209_1_1301 e)

private theorem ec99905_8209_1_1309 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1301 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1301 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8209_1_1301 e)

private theorem ec99905_8209_1_1310 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1301 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1301 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8209_1_1301 e)

private theorem ec99905_8209_1_1311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1292 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1292 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8209_1_1292 e)

private theorem ec99905_8209_1_1312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1287 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1287 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1287 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8209_1_1287 e)

private theorem ec99905_8209_1_1313 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1301 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1301 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1301 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8209_1_1301 e)

private theorem ec99905_8209_1_1314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1301 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1301 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1301 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8209_1_1301 e)

private theorem ec99905_8209_1_1315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1287 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1287 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8209_1_1287 e)

private theorem ec99905_8209_1_1316 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1287 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1287 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8209_1_1287 e)

private theorem ec99905_8209_1_1317 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1287 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1287 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1287 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8209_1_1287 e)

private theorem ec99905_8209_1_1318 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1301 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1301 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1301 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_8209_1_1301 e)

private theorem ec99905_8209_1_1319 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1292 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1292 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8209_1_1292 e)

private theorem ec99905_8209_1_1320 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1292 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1292 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1292 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8209_1_1292 e)

private theorem ec99905_8209_1_1321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1287 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1287 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8209_1_1287 e)

private theorem ec99905_8209_1_1322 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1292 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1292 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8209_1_1292 e)

private theorem ec99905_8209_1_1323 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1287 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1287 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1287 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_8209_1_1287 e)

private theorem ec99905_8209_1_1324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1292 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1292 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1292 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8209_1_1292 e)

private theorem ec99905_8209_1_1328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (ec99905_8209_1_1227 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_773 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8209_1_1227 e) (ec99905_8209_1_773 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8209_1_1227 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_8209_1_773 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8209_1_1227 e) (ec99905_8209_1_773 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_1227 e) → @LE.le Real Real.instLE (ec99905_8209_1_1227 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8209_1_1227 e) (ec99905_8209_1_773 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_773 e) → @LE.le Real Real.instLE (ec99905_8209_1_773 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8209_1_1227 e) (ec99905_8209_1_773 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8209_1_1227 e) (ec99905_8209_1_773 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8209_1_1227 e) (ec99905_8209_1_773 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_1227 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_773 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8209_1_1227 e) (ec99905_8209_1_773 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8209_1_1227 e) (ec99905_8209_1_773 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_1227 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_773 e)))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_8209_1_1227 e) (ec99905_8209_1_773 e)).2.2.2.2.2.2

private theorem ec99905_8209_1_1339 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e) ec99905_8209_1_83 (ec99905_8209_1_697 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_959 e ec99905_8209_1_83 (ec99905_8209_1_495 e) (ec99905_8209_1_697 e) (ec99905_8209_1_961 e)

private theorem ec99905_8209_1_1351 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_952 e) ec99905_8209_1_56 (ec99905_8209_1_672 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_991 e ec99905_8209_1_56 (ec99905_8209_1_639 e) (ec99905_8209_1_672 e) (ec99905_8209_1_988 e)

private theorem ec99905_8209_1_1356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_8209_1_1016 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 4) (ec99905_8209_1_885 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_8209_1_1016 e) (ec99905_8209_1_885 e) Bool.false (nat_lit 4) (nat_lit 0) (ec99905_8209_1_1011 e)

private theorem ec99905_8209_1_1360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e) ec99905_8209_1_79 ec99905_8209_1_653 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1010 e ec99905_8209_1_79 (ec99905_8209_1_678 e) ec99905_8209_1_653 (ec99905_8209_1_1012 e)

private theorem ec99905_8209_1_1361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec99905_8209_1_162 (ec99905_8209_1_152 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_225 ec99905_8209_1_478 (ec99905_8209_1_152 e) (ec99905_8209_1_225 ec99905_8209_1_424 ec99905_8209_1_478 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_8209_1_424 ec99905_8209_1_162 ec99905_8209_1_635) ec99905_8209_1_864) (ec99905_8209_1_795 e ec_h0)

private theorem ec99905_8209_1_1362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e) ec99905_8209_1_84 (ec99905_8209_1_811 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1026 e ec99905_8209_1_84 (ec99905_8209_1_495 e) (ec99905_8209_1_811 e) (ec99905_8209_1_1031 e)

private theorem ec99905_8209_1_1365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 598000) ec99905_8209_1_385 (ec99905_8209_1_1353 e) ec99905_8209_1_385 (ec99905_8209_1_1353 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 598000) ec99905_8209_1_385 (ec99905_8209_1_1353 e)

private theorem ec99905_8209_1_1367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 598000) ec99905_8209_1_385 (ec99905_8209_1_1353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 598000) ec99905_8209_1_385 (ec99905_8209_1_1353 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 598000) ec99905_8209_1_385 (ec99905_8209_1_1353 e)

private theorem ec99905_8209_1_1368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 598000) ec99905_8209_1_385 (ec99905_8209_1_1353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 598000) ec99905_8209_1_385 (ec99905_8209_1_1353 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_385 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 598000) ec99905_8209_1_385 (ec99905_8209_1_1353 e)

private theorem ec99905_8209_1_1369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 598000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 598000) ec99905_8209_1_385 (ec99905_8209_1_1353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 598000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 598000) ec99905_8209_1_385 (ec99905_8209_1_1353 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_385 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 598000) ec99905_8209_1_385 (ec99905_8209_1_1353 e)

private theorem ec99905_8209_1_1370 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1363 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1363 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_8209_1_1363 e)

private theorem ec99905_8209_1_1371 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1363 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1363 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1363 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8209_1_1363 e)

private theorem ec99905_8209_1_1372 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1363 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8209_1_1363 e)

private theorem ec99905_8209_1_1373 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1363 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1363 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_8209_1_1363 e)

private theorem ec99905_8209_1_1374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8209_1_1363 e)

private theorem ec99905_8209_1_1375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1363 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1363 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8209_1_1363 e)

private theorem ec99905_8209_1_1376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1363 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1363 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8209_1_1363 e)

private theorem ec99905_8209_1_1377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e) ec99905_8209_1_40 ec99905_8209_1_251 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_878 e ec99905_8209_1_40 (ec99905_8209_1_152 e) ec99905_8209_1_251 (ec99905_8209_1_1256 e)

private theorem ec99905_8209_1_1380 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e) ec99905_8209_1_116 (ec99905_8209_1_824 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1049 e ec99905_8209_1_116 ec99905_8209_1_446 (ec99905_8209_1_824 e) (ec99905_8209_1_1052 e)

private theorem ec99905_8209_1_1381 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e) ec99905_8209_1_118 ec99905_8209_1_801 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1050 e ec99905_8209_1_118 (ec99905_8209_1_546 e) ec99905_8209_1_801 (ec99905_8209_1_1057 e)

private theorem ec99905_8209_1_1385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) ec99905_8209_1_7 (ec99905_8209_1_620 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_880 e ec99905_8209_1_7 ec99905_8209_1_86 (ec99905_8209_1_620 e) (ec99905_8209_1_1255 e)

private theorem ec99905_8209_1_1390 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec99905_8209_1_186 (ec99905_8209_1_1025 e) ec99905_8209_1_136 (ec99905_8209_1_780 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1086 e ec99905_8209_1_136 (ec99905_8209_1_639 e) (ec99905_8209_1_780 e) (ec99905_8209_1_1078 e)

private theorem ec99905_8209_1_1395 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e) ec99905_8209_1_52 (ec99905_8209_1_822 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1111 e ec99905_8209_1_52 (ec99905_8209_1_694 e) (ec99905_8209_1_822 e) (ec99905_8209_1_1112 e)

private theorem ec99905_8209_1_1399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e) ec99905_8209_1_5 ec99905_8209_1_254 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_959 e ec99905_8209_1_5 (ec99905_8209_1_563 e) ec99905_8209_1_254 (ec99905_8209_1_1339 e)

private theorem ec99905_8209_1_1404 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_952 e) ec99905_8209_1_22 (ec99905_8209_1_559 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_991 e ec99905_8209_1_22 ec99905_8209_1_145 (ec99905_8209_1_559 e) (ec99905_8209_1_1351 e)

private theorem ec99905_8209_1_1407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e) ec99905_8209_1_36 ec99905_8209_1_280 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1010 e ec99905_8209_1_36 ec99905_8209_1_411 ec99905_8209_1_280 (ec99905_8209_1_1360 e)

private theorem ec99905_8209_1_1413 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e) ec99905_8209_1_12 ec99905_8209_1_244 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1026 e ec99905_8209_1_12 (ec99905_8209_1_673 e) ec99905_8209_1_244 (ec99905_8209_1_1362 e)

private theorem ec99905_8209_1_1415 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033398698040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033398698040) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_379 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e)

private theorem ec99905_8209_1_1416 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) ec99905_8209_1_379 (ec99905_8209_1_1411 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e)

private theorem ec99905_8209_1_1417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033398698040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033398698040) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_379 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e)

private theorem ec99905_8209_1_1420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033398698040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033398698040) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e)

private theorem ec99905_8209_1_1421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8209_1_1418 e)

private theorem ec99905_8209_1_1422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_8209_1_1418 e)

private theorem ec99905_8209_1_1423 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8209_1_1418 e)

private theorem ec99905_8209_1_1424 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8209_1_1418 e)

private theorem ec99905_8209_1_1425 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_8209_1_1418 e)

private theorem ec99905_8209_1_1426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8209_1_1418 e)

private theorem ec99905_8209_1_1427 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8209_1_1418 e)

private theorem ec99905_8209_1_1428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e) ec99905_8209_1_62 ec99905_8209_1_529 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1050 e ec99905_8209_1_62 ec99905_8209_1_446 ec99905_8209_1_529 (ec99905_8209_1_1381 e)

private theorem ec99905_8209_1_1429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e) ec99905_8209_1_55 (ec99905_8209_1_693 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1049 e ec99905_8209_1_55 ec99905_8209_1_151 (ec99905_8209_1_693 e) (ec99905_8209_1_1380 e)

private theorem ec99905_8209_1_1432 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e)) (ec99905_8209_1_678 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_104 ec99905_8209_1_71) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1187 e ec99905_8209_1_71 (ec99905_8209_1_678 e) (ec99905_8209_1_1036 e) (ec99905_8209_1_1193 e)

private theorem ec99905_8209_1_1433 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e) ec99905_8209_1_56 (ec99905_8209_1_1038 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1188 e ec99905_8209_1_56 (ec99905_8209_1_678 e) (ec99905_8209_1_1038 e) (ec99905_8209_1_1186 e)

private theorem ec99905_8209_1_1434 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e) ec99905_8209_1_71 (ec99905_8209_1_1036 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1190 e ec99905_8209_1_71 (ec99905_8209_1_678 e) (ec99905_8209_1_1036 e) (ec99905_8209_1_1193 e)

private theorem ec99905_8209_1_1435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e)) ec99905_8209_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_135 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_963 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52690948)) (ec99905_8209_1_1399 e)

private theorem ec99905_8209_1_1436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec99905_8209_1_186 (ec99905_8209_1_1025 e) ec99905_8209_1_54 (ec99905_8209_1_663 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1086 e ec99905_8209_1_54 ec99905_8209_1_145 (ec99905_8209_1_663 e) (ec99905_8209_1_1390 e)

private theorem ec99905_8209_1_1437 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) ec99905_8209_1_86 ec99905_8209_1_414 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8209_1_86) (Nat.mul n ec99905_8209_1_414) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1421 e ec99905_8209_1_86 ec99905_8209_1_414

private theorem ec99905_8209_1_1439 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) (ec99905_8209_1_678 e) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_678 e) y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_8209_1_1418 e) (ec99905_8209_1_678 e)

private theorem ec99905_8209_1_1440 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e)) (ec99905_8209_1_639 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_315 ec99905_8209_1_277) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1218 e ec99905_8209_1_277 (ec99905_8209_1_639 e) (ec99905_8209_1_1077 e) (ec99905_8209_1_1221 e)

private theorem ec99905_8209_1_1441 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e) ec99905_8209_1_277 (ec99905_8209_1_1077 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1214 e ec99905_8209_1_277 (ec99905_8209_1_639 e) (ec99905_8209_1_1077 e) (ec99905_8209_1_1221 e)

private theorem ec99905_8209_1_1442 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e)) ec99905_8209_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_143 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1015 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6322187665416)) (ec99905_8209_1_1407 e)

private theorem ec99905_8209_1_1445 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e) ec99905_8209_1_6 ec99905_8209_1_295 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1111 e ec99905_8209_1_6 (ec99905_8209_1_678 e) ec99905_8209_1_295 (ec99905_8209_1_1395 e)

private theorem ec99905_8209_1_1449 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_8209_1_69 (ec99905_8209_1_1230 e) ec99905_8209_1_27 (ec99905_8209_1_920 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_124 (ec99905_8209_1_1230 e) ec99905_8209_1_27 (ec99905_8209_1_1016 e) (ec99905_8209_1_920 e) (ec99905_8209_1_1242 e)

private theorem ec99905_8209_1_1452 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e) ec99905_8209_1_17 ec99905_8209_1_282 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1050 e ec99905_8209_1_17 ec99905_8209_1_151 ec99905_8209_1_282 (ec99905_8209_1_1428 e)

private theorem ec99905_8209_1_1454 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_750 e) (Nat.add ec99905_8209_1_218 ec99905_8209_1_183) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_8209_1_750 e) (ec99905_8209_1_481 e) (ec99905_8209_1_239 e) ec99905_8209_1_218 ec99905_8209_1_183 (ec99905_8209_1_755 e ec99905_8209_1_18 (ec99905_8209_1_481 e) (ec99905_8209_1_333 e) (ec99905_8209_1_754 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8209_1_750 e) (ec99905_8209_1_171 e) ec99905_8209_1_102 (nat_lit 6) (ec99905_8209_1_748 e (nat_lit 1) (ec99905_8209_1_171 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec99905_8209_1_1159 e))) (ec99905_8209_1_861 e)

private theorem ec99905_8209_1_1455 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e) ec99905_8209_1_4 (ec99905_8209_1_622 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1049 e ec99905_8209_1_4 ec99905_8209_1_86 (ec99905_8209_1_622 e) (ec99905_8209_1_1429 e)

private theorem ec99905_8209_1_1456 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e)) ec99905_8209_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_207 ec99905_8209_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1053 e ec99905_8209_1_4 ec99905_8209_1_86 (ec99905_8209_1_622 e) (ec99905_8209_1_1429 e)

private theorem ec99905_8209_1_1457 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec99905_8209_1_186 (ec99905_8209_1_1025 e) ec99905_8209_1_18 ec99905_8209_1_289 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1086 e ec99905_8209_1_18 (ec99905_8209_1_442 e) ec99905_8209_1_289 (ec99905_8209_1_1436 e)

private theorem ec99905_8209_1_1459 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980400) ec99905_8209_1_363 (ec99905_8209_1_1268 e) ec99905_8209_1_322 (ec99905_8209_1_1209 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1300 e ec99905_8209_1_322 ec99905_8209_1_424 (ec99905_8209_1_1209 e) (ec99905_8209_1_1296 e)

private theorem ec99905_8209_1_1460 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 485000) ec99905_8209_1_360 (ec99905_8209_1_1270 e) ec99905_8209_1_314 (ec99905_8209_1_1199 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1291 e ec99905_8209_1_314 (ec99905_8209_1_546 e) (ec99905_8209_1_1199 e) (ec99905_8209_1_1298 e)

private theorem ec99905_8209_1_1461 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 495200) ec99905_8209_1_367 (ec99905_8209_1_1267 e) ec99905_8209_1_310 (ec99905_8209_1_1207 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1302 e ec99905_8209_1_310 ec99905_8209_1_424 (ec99905_8209_1_1207 e) (ec99905_8209_1_1303 e)

private theorem ec99905_8209_1_1463 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e)) ec99905_8209_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_125 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1115 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6322192121860)) (ec99905_8209_1_1445 e)

private theorem ec99905_8209_1_1464 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e)) ec99905_8209_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_195 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1047 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640)) (ec99905_8209_1_1452 e)

private theorem ec99905_8209_1_1468 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e) ec99905_8209_1_22 (ec99905_8209_1_921 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1188 e ec99905_8209_1_22 ec99905_8209_1_411 (ec99905_8209_1_921 e) (ec99905_8209_1_1433 e)

private theorem ec99905_8209_1_1469 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e) ec99905_8209_1_31 (ec99905_8209_1_918 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1190 e ec99905_8209_1_31 ec99905_8209_1_411 (ec99905_8209_1_918 e) (ec99905_8209_1_1434 e)

private theorem ec99905_8209_1_1471 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e) ec99905_8209_1_215 (ec99905_8209_1_909 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1214 e ec99905_8209_1_215 (ec99905_8209_1_481 e) (ec99905_8209_1_909 e) (ec99905_8209_1_1441 e)

private theorem ec99905_8209_1_1472 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e)) (ec99905_8209_1_481 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_315 ec99905_8209_1_215) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1218 e ec99905_8209_1_215 (ec99905_8209_1_481 e) (ec99905_8209_1_909 e) (ec99905_8209_1_1441 e)

private theorem ec99905_8209_1_1475 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 598000) ec99905_8209_1_385 (ec99905_8209_1_1353 e) ec99905_8209_1_348 (ec99905_8209_1_1293 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1367 e ec99905_8209_1_348 (ec99905_8209_1_546 e) (ec99905_8209_1_1293 e) (ec99905_8209_1_1365 e)

private theorem ec99905_8209_1_1484 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1217 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_8209_1_481 e))) (Nat.mul (nat_lit 2) ec99905_8209_1_493) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1224 e (ec99905_8209_1_481 e) ec99905_8209_1_493 (nat_lit 2) (ec99905_8209_1_1220 e ec99905_8209_1_215 (ec99905_8209_1_481 e) (ec99905_8209_1_909 e) (ec99905_8209_1_1441 e))

private theorem ec99905_8209_1_1485 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e)) (ec99905_8209_1_171 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_315 ec99905_8209_1_130) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1218 e ec99905_8209_1_130 (ec99905_8209_1_171 e) (ec99905_8209_1_784 e) (ec99905_8209_1_1471 e)

private theorem ec99905_8209_1_1486 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e) ec99905_8209_1_130 (ec99905_8209_1_784 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1214 e ec99905_8209_1_130 (ec99905_8209_1_171 e) (ec99905_8209_1_784 e) (ec99905_8209_1_1471 e)

private theorem ec99905_8209_1_1487 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 485000) ec99905_8209_1_360 (ec99905_8209_1_1270 e) ec99905_8209_1_284 (ec99905_8209_1_1132 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1291 e ec99905_8209_1_284 ec99905_8209_1_424 (ec99905_8209_1_1132 e) (ec99905_8209_1_1460 e)

private theorem ec99905_8209_1_1488 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 495200) ec99905_8209_1_367 (ec99905_8209_1_1267 e) ec99905_8209_1_281 (ec99905_8209_1_1136 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1302 e ec99905_8209_1_281 ec99905_8209_1_478 (ec99905_8209_1_1136 e) (ec99905_8209_1_1461 e)

private theorem ec99905_8209_1_1489 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980400) ec99905_8209_1_363 (ec99905_8209_1_1268 e) ec99905_8209_1_258 (ec99905_8209_1_1135 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1300 e ec99905_8209_1_258 ec99905_8209_1_478 (ec99905_8209_1_1135 e) (ec99905_8209_1_1459 e)

private theorem ec99905_8209_1_1494 :
    @LT.lt Real Real.instLT ec99905_8209_1_515 ec99905_8209_1_174 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670 (Nat.add ec99905_8209_1_266 ec99905_8209_1_223) ec99905_8209_1_515 ec99905_8209_1_174 (Nat.mul (nat_lit 10) ec99905_8209_1_191) (Nat.mul (nat_lit 7) ec99905_8209_1_128) (ec99905_8209_1_731 ec99905_8209_1_446 ec99905_8209_1_191 (nat_lit 10) (ec99905_8209_1_726 ec99905_8209_1_45 ec99905_8209_1_446 ec99905_8209_1_250 ec99905_8209_1_723)) (ec99905_8209_1_736 ec99905_8209_1_86 ec99905_8209_1_128 (nat_lit 7) (ec99905_8209_1_720 (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_8209_1_1139)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_8209_1_722 ec99905_8209_1_484 ec99905_8209_1_165 ec99905_8209_1_266 ec99905_8209_1_223 (ec99905_8209_1_736 ec99905_8209_1_446 ec99905_8209_1_199 (nat_lit 100) (ec99905_8209_1_720 ec99905_8209_1_45 ec99905_8209_1_446 ec99905_8209_1_250 ec99905_8209_1_723)) (ec99905_8209_1_731 ec99905_8209_1_86 ec99905_8209_1_131 (nat_lit 70) (ec99905_8209_1_726 (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_8209_1_1139)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec99905_8209_1_1499 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e) ec99905_8209_1_73 (ec99905_8209_1_664 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1214 e ec99905_8209_1_73 ec99905_8209_1_145 (ec99905_8209_1_664 e) (ec99905_8209_1_1486 e)

private theorem ec99905_8209_1_1501 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) ec99905_8209_1_354 (ec99905_8209_1_1402 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1420 e ec99905_8209_1_354 (ec99905_8209_1_495 e) (ec99905_8209_1_1402 e) (ec99905_8209_1_1416 e)

private theorem ec99905_8209_1_1502 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 598000) ec99905_8209_1_385 (ec99905_8209_1_1353 e) ec99905_8209_1_329 (ec99905_8209_1_1244 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1367 e ec99905_8209_1_329 ec99905_8209_1_424 (ec99905_8209_1_1244 e) (ec99905_8209_1_1475 e)

private theorem ec99905_8209_1_1504 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 485000) ec99905_8209_1_360 (ec99905_8209_1_1270 e) ec99905_8209_1_219 (ec99905_8209_1_996 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1291 e ec99905_8209_1_219 ec99905_8209_1_478 (ec99905_8209_1_996 e) (ec99905_8209_1_1487 e)

private theorem ec99905_8209_1_1505 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 495200) ec99905_8209_1_367 (ec99905_8209_1_1267 e) ec99905_8209_1_204 (ec99905_8209_1_995 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1302 e ec99905_8209_1_204 (ec99905_8209_1_556 e) (ec99905_8209_1_995 e) (ec99905_8209_1_1488 e)

private theorem ec99905_8209_1_1506 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980400) ec99905_8209_1_363 (ec99905_8209_1_1268 e) ec99905_8209_1_226 (ec99905_8209_1_990 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1300 e ec99905_8209_1_226 (ec99905_8209_1_556 e) (ec99905_8209_1_990 e) (ec99905_8209_1_1489 e)

private theorem ec99905_8209_1_1509 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e) ec99905_8209_1_19 ec99905_8209_1_268 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1214 e ec99905_8209_1_19 (ec99905_8209_1_442 e) ec99905_8209_1_268 (ec99905_8209_1_1499 e)

private theorem ec99905_8209_1_1516 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8209_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_315 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1220 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) (ec99905_8209_1_1509 e)

private theorem ec99905_8209_1_1517 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec99905_8209_1_315 (ec99905_8209_1_1179 e)) ec99905_8209_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_315 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1218 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) (ec99905_8209_1_1509 e)

private theorem ec99905_8209_1_1521 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 485000) ec99905_8209_1_360 (ec99905_8209_1_1270 e) ec99905_8209_1_119 (ec99905_8209_1_799 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1291 e ec99905_8209_1_119 (ec99905_8209_1_556 e) (ec99905_8209_1_799 e) (ec99905_8209_1_1504 e)

private theorem ec99905_8209_1_1522 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980400) ec99905_8209_1_363 (ec99905_8209_1_1268 e) ec99905_8209_1_141 (ec99905_8209_1_826 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1300 e ec99905_8209_1_141 ec99905_8209_1_446 (ec99905_8209_1_826 e) (ec99905_8209_1_1506 e)

private theorem ec99905_8209_1_1523 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 495200) ec99905_8209_1_367 (ec99905_8209_1_1267 e) ec99905_8209_1_117 (ec99905_8209_1_827 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1302 e ec99905_8209_1_117 ec99905_8209_1_446 (ec99905_8209_1_827 e) (ec99905_8209_1_1505 e)

private theorem ec99905_8209_1_1527 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 598000) ec99905_8209_1_385 (ec99905_8209_1_1353 e) ec99905_8209_1_285 (ec99905_8209_1_1165 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1367 e ec99905_8209_1_285 ec99905_8209_1_478 (ec99905_8209_1_1165 e) (ec99905_8209_1_1502 e)

private theorem ec99905_8209_1_1531 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)

private theorem ec99905_8209_1_1533 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)

private theorem ec99905_8209_1_1534 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)

private theorem ec99905_8209_1_1535 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_738 (ec99905_8209_1_1529 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)

private theorem ec99905_8209_1_1536 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8209_1_1532 e)

private theorem ec99905_8209_1_1537 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8209_1_1532 e)

private theorem ec99905_8209_1_1538 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_8209_1_1532 e)

private theorem ec99905_8209_1_1539 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8209_1_1532 e)

private theorem ec99905_8209_1_1540 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8209_1_1532 e)

private theorem ec99905_8209_1_1541 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8209_1_1532 e)

private theorem ec99905_8209_1_1542 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8209_1_1532 e)

private theorem ec99905_8209_1_1543 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_8209_1_1532 e)

private theorem ec99905_8209_1_1544 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_8209_1_1532 e)

private theorem ec99905_8209_1_1545 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 485000) ec99905_8209_1_360 (ec99905_8209_1_1270 e) ec99905_8209_1_67 (ec99905_8209_1_528 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1291 e ec99905_8209_1_67 ec99905_8209_1_446 (ec99905_8209_1_528 e) (ec99905_8209_1_1521 e)

private theorem ec99905_8209_1_1546 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 495200) ec99905_8209_1_367 (ec99905_8209_1_1267 e)) (ec99905_8209_1_152 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_367 ec99905_8209_1_65) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1289 e ec99905_8209_1_65 (ec99905_8209_1_152 e) (ec99905_8209_1_687 e) (ec99905_8209_1_1523 e)

private theorem ec99905_8209_1_1547 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980400) ec99905_8209_1_363 (ec99905_8209_1_1268 e) ec99905_8209_1_75 (ec99905_8209_1_699 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1300 e ec99905_8209_1_75 (ec99905_8209_1_152 e) (ec99905_8209_1_699 e) (ec99905_8209_1_1522 e)

private theorem ec99905_8209_1_1548 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980400) ec99905_8209_1_363 (ec99905_8209_1_1268 e)) (ec99905_8209_1_152 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_363 ec99905_8209_1_75) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1299 e ec99905_8209_1_75 (ec99905_8209_1_152 e) (ec99905_8209_1_699 e) (ec99905_8209_1_1522 e)

private theorem ec99905_8209_1_1549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 495200) ec99905_8209_1_367 (ec99905_8209_1_1267 e) ec99905_8209_1_65 (ec99905_8209_1_687 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1302 e ec99905_8209_1_65 (ec99905_8209_1_152 e) (ec99905_8209_1_687 e) (ec99905_8209_1_1523 e)

private theorem ec99905_8209_1_1550 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) ec99905_8209_1_446 ec99905_8209_1_820 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8209_1_446) (Nat.mul n ec99905_8209_1_820) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1542 e ec99905_8209_1_446 ec99905_8209_1_820

private theorem ec99905_8209_1_1553 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) ec99905_8209_1_307 (ec99905_8209_1_1393 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1420 e ec99905_8209_1_307 (ec99905_8209_1_673 e) (ec99905_8209_1_1393 e) (ec99905_8209_1_1501 e)

private theorem ec99905_8209_1_1554 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 485000) ec99905_8209_1_360 (ec99905_8209_1_1270 e)) (ec99905_8209_1_152 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_360 ec99905_8209_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1294 e ec99905_8209_1_0 (ec99905_8209_1_152 e) ec99905_8209_1_245 (ec99905_8209_1_1545 e)

private theorem ec99905_8209_1_1555 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 485000) ec99905_8209_1_360 (ec99905_8209_1_1270 e) ec99905_8209_1_0 ec99905_8209_1_245 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1291 e ec99905_8209_1_0 (ec99905_8209_1_152 e) ec99905_8209_1_245 (ec99905_8209_1_1545 e)

private theorem ec99905_8209_1_1556 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1217 e) (Nat.mul (Nat.succ (nat_lit 1)) ec99905_8209_1_392) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1223 e ec99905_8209_1_392 Bool.true (nat_lit 1) (ec99905_8209_1_1226 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_86 (nat_lit 0) ec99905_8209_1_352 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8209_1_1217 e)) (ec99905_8209_1_1517 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec99905_8209_1_1558 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980400) ec99905_8209_1_363 (ec99905_8209_1_1268 e)) ec99905_8209_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_363 ec99905_8209_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1299 e ec99905_8209_1_41 ec99905_8209_1_86 (ec99905_8209_1_617 e) (ec99905_8209_1_1547 e)

private theorem ec99905_8209_1_1559 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 495200) ec99905_8209_1_367 (ec99905_8209_1_1267 e)) ec99905_8209_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_367 ec99905_8209_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1289 e ec99905_8209_1_16 ec99905_8209_1_86 (ec99905_8209_1_619 e) (ec99905_8209_1_1549 e)

private theorem ec99905_8209_1_1560 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980400) ec99905_8209_1_363 (ec99905_8209_1_1268 e) ec99905_8209_1_41 (ec99905_8209_1_617 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1300 e ec99905_8209_1_41 ec99905_8209_1_86 (ec99905_8209_1_617 e) (ec99905_8209_1_1547 e)

private theorem ec99905_8209_1_1561 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 495200) ec99905_8209_1_367 (ec99905_8209_1_1267 e) ec99905_8209_1_16 (ec99905_8209_1_619 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1302 e ec99905_8209_1_16 ec99905_8209_1_86 (ec99905_8209_1_619 e) (ec99905_8209_1_1549 e)

private theorem ec99905_8209_1_1562 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 598000) ec99905_8209_1_385 (ec99905_8209_1_1353 e) ec99905_8209_1_201 (ec99905_8209_1_1087 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1367 e ec99905_8209_1_201 (ec99905_8209_1_556 e) (ec99905_8209_1_1087 e) (ec99905_8209_1_1527 e)

private theorem ec99905_8209_1_1563 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)

private theorem ec99905_8209_1_1564 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)

private theorem ec99905_8209_1_1565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_840 (ec99905_8209_1_1557 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)

private theorem ec99905_8209_1_1566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348170606534222684459880447200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348170606534222684459880447200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)

private theorem ec99905_8209_1_1568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8209_1_1567 e)

private theorem ec99905_8209_1_1569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_8209_1_1567 e)

private theorem ec99905_8209_1_1570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8209_1_1567 e)

private theorem ec99905_8209_1_1571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_8209_1_1567 e)

private theorem ec99905_8209_1_1572 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8209_1_1567 e)

private theorem ec99905_8209_1_1573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8209_1_1567 e)

private theorem ec99905_8209_1_1574 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8209_1_1567 e)

private theorem ec99905_8209_1_1575 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_8209_1_1567 e)

private theorem ec99905_8209_1_1576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec99905_8209_1_1567 e)

private theorem ec99905_8209_1_1577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8209_1_1567 e)

private theorem ec99905_8209_1_1578 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1217 e) (Nat.add ec99905_8209_1_491 ec99905_8209_1_500) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_8209_1_1217 e) (ec99905_8209_1_239 e) (ec99905_8209_1_481 e) ec99905_8209_1_491 ec99905_8209_1_500 (ec99905_8209_1_1224 e (ec99905_8209_1_171 e) ec99905_8209_1_451 (nat_lit 6) (ec99905_8209_1_1220 e ec99905_8209_1_130 (ec99905_8209_1_171 e) (ec99905_8209_1_784 e) (ec99905_8209_1_1471 e))) (ec99905_8209_1_1472 e) (ec99905_8209_1_861 e)

private theorem ec99905_8209_1_1579 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) ec99905_8209_1_86 ec99905_8209_1_856 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8209_1_86) (Nat.mul n ec99905_8209_1_856) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1574 e ec99905_8209_1_86 ec99905_8209_1_856

private theorem ec99905_8209_1_1580 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) ec99905_8209_1_446 ec99905_8209_1_890 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8209_1_446) (Nat.mul n ec99905_8209_1_890) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1574 e ec99905_8209_1_446 ec99905_8209_1_890

private theorem ec99905_8209_1_1582 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 485000) ec99905_8209_1_360 (ec99905_8209_1_1270 e)) ec99905_8209_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_360 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1294 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 485000)) (ec99905_8209_1_1555 e)

private theorem ec99905_8209_1_1583 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1217 e) (Nat.add ec99905_8209_1_388 ec99905_8209_1_500) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1222 e (ec99905_8209_1_442 e) (ec99905_8209_1_481 e) ec99905_8209_1_388 ec99905_8209_1_500 (ec99905_8209_1_1220 e ec99905_8209_1_19 (ec99905_8209_1_442 e) ec99905_8209_1_268 (ec99905_8209_1_1499 e)) (ec99905_8209_1_1472 e) (ec99905_8209_1_283 e)

private theorem ec99905_8209_1_1585 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 598000) ec99905_8209_1_385 (ec99905_8209_1_1353 e) ec99905_8209_1_133 (ec99905_8209_1_798 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1367 e ec99905_8209_1_133 (ec99905_8209_1_703 e) (ec99905_8209_1_798 e) (ec99905_8209_1_1562 e)

private theorem ec99905_8209_1_1586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) ec99905_8209_1_259 (ec99905_8209_1_1358 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1420 e ec99905_8209_1_259 (ec99905_8209_1_694 e) (ec99905_8209_1_1358 e) (ec99905_8209_1_1553 e)

private theorem ec99905_8209_1_1587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 598000) ec99905_8209_1_385 (ec99905_8209_1_1353 e) ec99905_8209_1_81 (ec99905_8209_1_522 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1367 e ec99905_8209_1_81 ec99905_8209_1_446 (ec99905_8209_1_522 e) (ec99905_8209_1_1585 e)

private theorem ec99905_8209_1_1588 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec99905_8209_1_175 (ec99905_8209_1_563 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) (Nat.add ec99905_8209_1_618 ec99905_8209_1_564) ec99905_8209_1_175 (ec99905_8209_1_563 e) (Nat.mul (nat_lit 200) ec99905_8209_1_263) (ec99905_8209_1_176 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8209_1_889 e) ec99905_8209_1_86 ec99905_8209_1_263 (nat_lit 200) (ec99905_8209_1_887 e ec99905_8209_1_7 ec99905_8209_1_86 (ec99905_8209_1_620 e) (ec99905_8209_1_1255 e))) (ec99905_8209_1_886 e (nat_lit 1) (ec99905_8209_1_563 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812)) (ec99905_8209_1_1385 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8209_1_889 e) ec99905_8209_1_618 ec99905_8209_1_564 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8209_1_889 e) ec99905_8209_1_588 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8209_1_889 e) ec99905_8209_1_162 (ec99905_8209_1_152 e) ec99905_8209_1_305 ec99905_8209_1_317 (ec99905_8209_1_894 e ec99905_8209_1_86 ec99905_8209_1_256 (nat_lit 100) (ec99905_8209_1_886 e ec99905_8209_1_7 ec99905_8209_1_86 (ec99905_8209_1_620 e) (ec99905_8209_1_1255 e))) (ec99905_8209_1_887 e ec99905_8209_1_66 (ec99905_8209_1_152 e) (ec99905_8209_1_689 e) (ec99905_8209_1_892 e)) (ec99905_8209_1_1361 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_8209_1_889 e) (ec99905_8209_1_233 e) (ec99905_8209_1_563 e) ec99905_8209_1_347 ec99905_8209_1_203 (ec99905_8209_1_894 e (ec99905_8209_1_152 e) ec99905_8209_1_332 (nat_lit 2) (ec99905_8209_1_886 e ec99905_8209_1_66 (ec99905_8209_1_152 e) (ec99905_8209_1_689 e) (ec99905_8209_1_892 e))) (ec99905_8209_1_887 e (nat_lit 1) (ec99905_8209_1_563 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812)) (ec99905_8209_1_1385 e)) (ec99905_8209_1_402 e)))

private theorem ec99905_8209_1_1590 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 598000) ec99905_8209_1_385 (ec99905_8209_1_1353 e)) (ec99905_8209_1_152 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_385 ec99905_8209_1_34) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1369 e ec99905_8209_1_34 (ec99905_8209_1_152 e) ec99905_8209_1_292 (ec99905_8209_1_1587 e)

private theorem ec99905_8209_1_1591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 598000) ec99905_8209_1_385 (ec99905_8209_1_1353 e) ec99905_8209_1_34 ec99905_8209_1_292 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1367 e ec99905_8209_1_34 (ec99905_8209_1_152 e) ec99905_8209_1_292 (ec99905_8209_1_1587 e)

private theorem ec99905_8209_1_1592 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1217 e) (Nat.add ec99905_8209_1_423 ec99905_8209_1_400) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1222 e ec99905_8209_1_145 ec99905_8209_1_156 ec99905_8209_1_423 ec99905_8209_1_400 (ec99905_8209_1_1220 e ec99905_8209_1_73 ec99905_8209_1_145 (ec99905_8209_1_664 e) (ec99905_8209_1_1486 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8209_1_1217 e) ec99905_8209_1_86 ec99905_8209_1_352 (nat_lit 4) (ec99905_8209_1_1517 e)) ec99905_8209_1_532

private theorem ec99905_8209_1_1593 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 598000) ec99905_8209_1_385 (ec99905_8209_1_1353 e)) ec99905_8209_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_385 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1369 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 598000)) (ec99905_8209_1_1591 e)

private theorem ec99905_8209_1_1594 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) ec99905_8209_1_188 (ec99905_8209_1_1203 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1420 e ec99905_8209_1_188 (ec99905_8209_1_1016 e) (ec99905_8209_1_1203 e) (ec99905_8209_1_1586 e)

private theorem ec99905_8209_1_1595 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1217 e) (Nat.add ec99905_8209_1_549 ec99905_8209_1_666) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1222 e (ec99905_8209_1_639 e) (ec99905_8209_1_603 e) ec99905_8209_1_549 ec99905_8209_1_666 (ec99905_8209_1_1220 e ec99905_8209_1_277 (ec99905_8209_1_639 e) (ec99905_8209_1_1077 e) (ec99905_8209_1_1221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_8209_1_1217 e) (ec99905_8209_1_442 e) ec99905_8209_1_145 ec99905_8209_1_383 ec99905_8209_1_426 (ec99905_8209_1_1218 e ec99905_8209_1_19 (ec99905_8209_1_442 e) ec99905_8209_1_268 (ec99905_8209_1_1499 e)) (ec99905_8209_1_1218 e ec99905_8209_1_73 ec99905_8209_1_145 (ec99905_8209_1_664 e) (ec99905_8209_1_1486 e))) (ec99905_8209_1_490 e)

private theorem ec99905_8209_1_1596 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) ec99905_8209_1_139 (ec99905_8209_1_1096 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1420 e ec99905_8209_1_139 (ec99905_8209_1_678 e) (ec99905_8209_1_1096 e) (ec99905_8209_1_1594 e)

private theorem ec99905_8209_1_1597 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e)) (ec99905_8209_1_678 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_379 ec99905_8209_1_139) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1415 e ec99905_8209_1_139 (ec99905_8209_1_678 e) (ec99905_8209_1_1096 e) (ec99905_8209_1_1594 e)

private theorem ec99905_8209_1_1598 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_639 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_208 (ec99905_8209_1_952 e) (Nat.add ec99905_8209_1_276 ec99905_8209_1_771) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_639 e) (nat_lit 0) ec99905_8209_1_340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_8209_1_994 e)) (ec99905_8209_1_992 e ec99905_8209_1_56 (ec99905_8209_1_639 e) (ec99905_8209_1_672 e) (ec99905_8209_1_988 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_8209_1_1003 e ec99905_8209_1_276 ec99905_8209_1_771 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8209_1_994 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_442 e) (nat_lit 0) ec99905_8209_1_230 (ec99905_8209_1_1001 e) (ec99905_8209_1_989 e (nat_lit 1) (ec99905_8209_1_442 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_8209_1_1404 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_8209_1_389 e)).1) (ec99905_8209_1_1003 e ec99905_8209_1_336 ec99905_8209_1_660 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8209_1_994 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_145 (nat_lit 0) ec99905_8209_1_287 (ec99905_8209_1_1001 e) (ec99905_8209_1_989 e ec99905_8209_1_22 ec99905_8209_1_145 (ec99905_8209_1_559 e) (ec99905_8209_1_1351 e)) (ec99905_8209_1_105 ec99905_8209_1_530 ec99905_8209_1_641 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_145 (nat_lit 0) ec99905_8209_1_200 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec99905_8209_1_632) (ec99905_8209_1_626 ec99905_8209_1_27 ec99905_8209_1_145 ec99905_8209_1_269 ec99905_8209_1_637) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec99905_8209_1_632 ec99905_8209_1_299 ec99905_8209_1_433 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec99905_8209_1_632 ec99905_8209_1_217 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_8209_1_632 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_86 (nat_lit 0) ec99905_8209_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec99905_8209_1_632) (ec99905_8209_1_624 (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec99905_8209_1_978) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec99905_8209_1_632 ec99905_8209_1_156 ec99905_8209_1_145 ec99905_8209_1_227 ec99905_8209_1_182 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_8209_1_632 ec99905_8209_1_86 ec99905_8209_1_120 (nat_lit 4) (ec99905_8209_1_626 (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec99905_8209_1_978)) (ec99905_8209_1_624 ec99905_8209_1_27 ec99905_8209_1_145 ec99905_8209_1_269 ec99905_8209_1_637) ec99905_8209_1_532)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_8209_1_994 e) (ec99905_8209_1_603 e) (ec99905_8209_1_639 e) ec99905_8209_1_456 ec99905_8209_1_328 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_8209_1_994 e) (ec99905_8209_1_442 e) ec99905_8209_1_145 ec99905_8209_1_209 ec99905_8209_1_252 (ec99905_8209_1_992 e (nat_lit 1) (ec99905_8209_1_442 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_8209_1_1404 e)) (ec99905_8209_1_992 e ec99905_8209_1_22 ec99905_8209_1_145 (ec99905_8209_1_559 e) (ec99905_8209_1_1351 e))) (ec99905_8209_1_989 e ec99905_8209_1_56 (ec99905_8209_1_639 e) (ec99905_8209_1_672 e) (ec99905_8209_1_988 e)) (ec99905_8209_1_490 e))))

private theorem ec99905_8209_1_1599 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) ec99905_8209_1_70 (ec99905_8209_1_967 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1420 e ec99905_8209_1_70 ec99905_8209_1_411 (ec99905_8209_1_967 e) (ec99905_8209_1_1596 e)

private theorem ec99905_8209_1_1600 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) ec99905_8209_1_33 ec99905_8209_1_267 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1420 e ec99905_8209_1_33 (ec99905_8209_1_885 e) ec99905_8209_1_267 (ec99905_8209_1_1599 e)

private theorem ec99905_8209_1_1601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_734 (ec99905_8209_1_1526 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_734 (ec99905_8209_1_650 e) (ec99905_8209_1_1526 e) (ec99905_8209_1_1535 e)

private theorem ec99905_8209_1_1602 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e)) ec99905_8209_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_379 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1415 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9671406556917033398698040)) (ec99905_8209_1_1600 e)

private theorem ec99905_8209_1_1603 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_819 (ec99905_8209_1_1552 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_819 (ec99905_8209_1_495 e) (ec99905_8209_1_1552 e) (ec99905_8209_1_1565 e)

private theorem ec99905_8209_1_1604 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_885 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_208 (ec99905_8209_1_1167 e) (Nat.add ec99905_8209_1_359 ec99905_8209_1_758) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_885 e) (nat_lit 0) ec99905_8209_1_209 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_8209_1_1194 e)) (ec99905_8209_1_1191 e (nat_lit 1) (ec99905_8209_1_885 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_8209_1_1468 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_8209_1_1195 e ec99905_8209_1_359 ec99905_8209_1_758 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8209_1_1194 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_678 e) (nat_lit 0) ec99905_8209_1_328 (ec99905_8209_1_1198 e) (ec99905_8209_1_1192 e ec99905_8209_1_56 (ec99905_8209_1_678 e) (ec99905_8209_1_1038 e) (ec99905_8209_1_1186 e)) (ec99905_8209_1_681 e)) (ec99905_8209_1_1195 e ec99905_8209_1_336 ec99905_8209_1_656 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8209_1_1194 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_411 (nat_lit 0) ec99905_8209_1_287 (ec99905_8209_1_1198 e) (ec99905_8209_1_1192 e ec99905_8209_1_22 ec99905_8209_1_411 (ec99905_8209_1_921 e) (ec99905_8209_1_1433 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_411 (ec99905_8209_1_108 ec99905_8209_1_662 (Nat.add ec99905_8209_1_300 ec99905_8209_1_413) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_411 (nat_lit 0) ec99905_8209_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec99905_8209_1_707) (ec99905_8209_1_710 ec99905_8209_1_22 ec99905_8209_1_411 ec99905_8209_1_288 ec99905_8209_1_705) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec99905_8209_1_707 ec99905_8209_1_300 ec99905_8209_1_413 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec99905_8209_1_707 ec99905_8209_1_190 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_8209_1_707 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_86 (nat_lit 0) ec99905_8209_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec99905_8209_1_707) (ec99905_8209_1_708 (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec99905_8209_1_1129) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec99905_8209_1_707 ec99905_8209_1_163 ec99905_8209_1_411 ec99905_8209_1_202 ec99905_8209_1_180 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_8209_1_707 ec99905_8209_1_86 ec99905_8209_1_129 (nat_lit 2) (ec99905_8209_1_710 (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec99905_8209_1_1129)) (ec99905_8209_1_708 ec99905_8209_1_22 ec99905_8209_1_411 ec99905_8209_1_288 ec99905_8209_1_705) ec99905_8209_1_625))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_8209_1_1194 e) (ec99905_8209_1_850 e) (ec99905_8209_1_885 e) ec99905_8209_1_536 ec99905_8209_1_230 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_8209_1_1194 e) (ec99905_8209_1_678 e) ec99905_8209_1_411 ec99905_8209_1_340 ec99905_8209_1_252 (ec99905_8209_1_1191 e ec99905_8209_1_56 (ec99905_8209_1_678 e) (ec99905_8209_1_1038 e) (ec99905_8209_1_1186 e)) (ec99905_8209_1_1191 e ec99905_8209_1_22 ec99905_8209_1_411 (ec99905_8209_1_921 e) (ec99905_8209_1_1433 e))) (ec99905_8209_1_1192 e (nat_lit 1) (ec99905_8209_1_885 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_8209_1_1468 e)) (ec99905_8209_1_851 e))))

private theorem ec99905_8209_1_1605 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_714 (ec99905_8209_1_1518 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_714 (ec99905_8209_1_1033 e) (ec99905_8209_1_1518 e) (ec99905_8209_1_1601 e)

private theorem ec99905_8209_1_1606 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1363 e) (Nat.add ec99905_8209_1_817 ec99905_8209_1_519) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1371 e ec99905_8209_1_817 ec99905_8209_1_519 Bool.false Bool.true (ec99905_8209_1_1375 e ec99905_8209_1_792 Bool.false (nat_lit 1399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8209_1_1363 e) ec99905_8209_1_478 (ec99905_8209_1_152 e) ec99905_8209_1_607 ec99905_8209_1_457 (ec99905_8209_1_1368 e ec99905_8209_1_285 ec99905_8209_1_478 (ec99905_8209_1_1165 e) (ec99905_8209_1_1502 e)) (ec99905_8209_1_1590 e) (ec99905_8209_1_795 e ec_h0))) (ec99905_8209_1_1375 e ec99905_8209_1_458 Bool.true (nat_lit 139789) (ec99905_8209_1_1376 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_86 (nat_lit 0) ec99905_8209_1_432 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8209_1_1363 e)) (ec99905_8209_1_1593 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec99905_8209_1_1607 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_8209_1_169 (ec99905_8209_1_673 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e) (Nat.add ec99905_8209_1_596 ec99905_8209_1_590) ec99905_8209_1_169 (ec99905_8209_1_673 e) (Nat.mul (nat_lit 24117248) ec99905_8209_1_228) (ec99905_8209_1_159 ec99905_8209_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8209_1_1027 e) ec99905_8209_1_86 ec99905_8209_1_228 (nat_lit 24117248) (ec99905_8209_1_1029 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96469004)) (ec99905_8209_1_1413 e))) (ec99905_8209_1_1028 e ec99905_8209_1_12 (ec99905_8209_1_673 e) ec99905_8209_1_244 (ec99905_8209_1_1362 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8209_1_1027 e) ec99905_8209_1_596 ec99905_8209_1_590 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8209_1_1027 e) ec99905_8209_1_550 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8209_1_1027 e) ec99905_8209_1_177 (ec99905_8209_1_495 e) ec99905_8209_1_270 ec99905_8209_1_338 (ec99905_8209_1_1039 e ec99905_8209_1_86 ec99905_8209_1_197 (nat_lit 12058624) (ec99905_8209_1_1028 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96469004)) (ec99905_8209_1_1413 e))) (ec99905_8209_1_1029 e ec99905_8209_1_84 (ec99905_8209_1_495 e) (ec99905_8209_1_811 e) (ec99905_8209_1_1031 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e) (Nat.add ec99905_8209_1_574 ec99905_8209_1_679) ec99905_8209_1_177 (ec99905_8209_1_495 e) (Nat.mul (nat_lit 12058624) ec99905_8209_1_213) (ec99905_8209_1_167 ec99905_8209_1_83) (ec99905_8209_1_1044 e (nat_lit 12058624) (ec99905_8209_1_1435 e)) (ec99905_8209_1_960 e ec99905_8209_1_83 (ec99905_8209_1_495 e) (ec99905_8209_1_697 e) (ec99905_8209_1_961 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8209_1_962 e) ec99905_8209_1_574 ec99905_8209_1_679 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8209_1_962 e) ec99905_8209_1_479 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8209_1_962 e) ec99905_8209_1_175 (ec99905_8209_1_563 e) ec99905_8209_1_261 ec99905_8209_1_249 (ec99905_8209_1_966 e ec99905_8209_1_86 ec99905_8209_1_192 (nat_lit 200) (ec99905_8209_1_960 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52690948)) (ec99905_8209_1_1399 e))) (ec99905_8209_1_963 e ec99905_8209_1_5 (ec99905_8209_1_563 e) ec99905_8209_1_254 (ec99905_8209_1_1339 e)) (ec99905_8209_1_1588 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8209_1_962 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8209_1_563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_495 e) ec99905_8209_1_160) ec99905_8209_1_326 ec99905_8209_1_541 (ec99905_8209_1_966 e (ec99905_8209_1_563 e) ec99905_8209_1_260 (nat_lit 65536) (ec99905_8209_1_960 e ec99905_8209_1_5 (ec99905_8209_1_563 e) ec99905_8209_1_254 (ec99905_8209_1_1339 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_8209_1_962 e) (ec99905_8209_1_495 e) ec99905_8209_1_160 ec99905_8209_1_330 ec99905_8209_1_264 (ec99905_8209_1_963 e ec99905_8209_1_83 (ec99905_8209_1_495 e) (ec99905_8209_1_697 e) (ec99905_8209_1_961 e)) (ec99905_8209_1_1044 e (nat_lit 1048576) (ec99905_8209_1_1435 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_8209_1_495 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_8209_1_98 e) ec99905_8209_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_8209_1_1027 e) (ec99905_8209_1_566 e) (ec99905_8209_1_673 e) ec99905_8209_1_351 ec99905_8209_1_297 (ec99905_8209_1_1039 e (ec99905_8209_1_495 e) ec99905_8209_1_335 (nat_lit 2) (ec99905_8209_1_1028 e ec99905_8209_1_84 (ec99905_8209_1_495 e) (ec99905_8209_1_811 e) (ec99905_8209_1_1031 e))) (ec99905_8209_1_1029 e ec99905_8209_1_12 (ec99905_8209_1_673 e) ec99905_8209_1_244 (ec99905_8209_1_1362 e)) (ec99905_8209_1_1076 e)))

private theorem ec99905_8209_1_1608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1363 e) (Nat.add ec99905_8209_1_829 ec99905_8209_1_876) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1371 e ec99905_8209_1_829 ec99905_8209_1_876 Bool.false Bool.false (ec99905_8209_1_1375 e ec99905_8209_1_810 Bool.false (nat_lit 1399) (ec99905_8209_1_1373 e ec99905_8209_1_162 ec99905_8209_1_424 ec99905_8209_1_471 ec99905_8209_1_627 (ec99905_8209_1_1374 e ec99905_8209_1_86 ec99905_8209_1_431 (nat_lit 100) (ec99905_8209_1_1368 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 598000)) (ec99905_8209_1_1591 e))) (ec99905_8209_1_1369 e ec99905_8209_1_329 ec99905_8209_1_424 (ec99905_8209_1_1244 e) (ec99905_8209_1_1475 e)) ec99905_8209_1_635)) (ec99905_8209_1_1375 e ec99905_8209_1_857 Bool.false (nat_lit 99) (ec99905_8209_1_1370 e (ec99905_8209_1_703 e) (ec99905_8209_1_589 e) ec99905_8209_1_533 ec99905_8209_1_657 (ec99905_8209_1_1368 e ec99905_8209_1_133 (ec99905_8209_1_703 e) (ec99905_8209_1_798 e) (ec99905_8209_1_1562 e)) (ec99905_8209_1_1372 e (ec99905_8209_1_546 e) ec99905_8209_1_644 (nat_lit 12) (ec99905_8209_1_1369 e ec99905_8209_1_348 (ec99905_8209_1_546 e) (ec99905_8209_1_1293 e) (ec99905_8209_1_1365 e))) (ec99905_8209_1_651 e)))

private theorem ec99905_8209_1_1609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec99905_8209_1_673 e) (ec99905_8209_1_694 e) → @LT.lt Real Real.instLT ec99905_8209_1_169 (ec99905_8209_1_694 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec99905_8209_1_169 (ec99905_8209_1_673 e) (ec99905_8209_1_694 e) (ec99905_8209_1_1607 e ec_h0)

private theorem ec99905_8209_1_1610 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_678 e) ec99905_8209_1_160) (Nat.add ec99905_8209_1_565 ec99905_8209_1_463) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1439 e ec99905_8209_1_160 ec99905_8209_1_565 ec99905_8209_1_463 (ec99905_8209_1_1597 e) (ec99905_8209_1_1437 e (nat_lit 1048576) (ec99905_8209_1_1602 e))

private theorem ec99905_8209_1_1611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_673 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_809) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_809 (ec99905_8209_1_673 e) (ec99905_8209_1_1551 e) (ec99905_8209_1_1603 e)

private theorem ec99905_8209_1_1612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (ec99905_8209_1_673 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_809) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_809 (ec99905_8209_1_673 e) (ec99905_8209_1_1551 e) (ec99905_8209_1_1603 e)

private theorem ec99905_8209_1_1613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_809 (ec99905_8209_1_1551 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_809 (ec99905_8209_1_673 e) (ec99905_8209_1_1551 e) (ec99905_8209_1_1603 e)

private theorem ec99905_8209_1_1614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1363 e) ec99905_8209_1_1123 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1363 e) (Nat.add ec99905_8209_1_953 ec99905_8209_1_1123) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1371 e ec99905_8209_1_953 ec99905_8209_1_1123 Bool.true Bool.true (ec99905_8209_1_1606 e ec_h0)

private theorem ec99905_8209_1_1615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_8209_1_169 (ec99905_8209_1_694 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1609 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec99905_8209_1_694 e) (ec99905_8209_1_673 e) (ec99905_8209_1_682 e))

private theorem ec99905_8209_1_1616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1363 e) ec99905_8209_1_1125 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1363 e) (Nat.add ec99905_8209_1_1134 ec99905_8209_1_1125) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1371 e ec99905_8209_1_1134 ec99905_8209_1_1125 Bool.false Bool.false (ec99905_8209_1_1608 e)

private theorem ec99905_8209_1_1617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8209_1_411 ec99905_8209_1_163 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_502 ec99905_8209_1_448) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1425 e ec99905_8209_1_411 ec99905_8209_1_163 ec99905_8209_1_502 ec99905_8209_1_448 (ec99905_8209_1_1417 e ec99905_8209_1_70 ec99905_8209_1_411 (ec99905_8209_1_967 e) (ec99905_8209_1_1596 e)) (ec99905_8209_1_1437 e (nat_lit 2) (ec99905_8209_1_1602 e))

private theorem ec99905_8209_1_1618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_502 ec99905_8209_1_448) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1617 e ec99905_8209_1_625

private theorem ec99905_8209_1_1619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_8209_1_640 (ec99905_8209_1_546 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e) (Nat.add ec99905_8209_1_807 ec99905_8209_1_785) ec99905_8209_1_640 (ec99905_8209_1_546 e) (Nat.add ec99905_8209_1_334 ec99905_8209_1_386) (ec99905_8209_1_236 ec99905_8209_1_118) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_8209_1_1046 e) ec99905_8209_1_151 ec99905_8209_1_505 ec99905_8209_1_334 ec99905_8209_1_386 (ec99905_8209_1_1047 e ec99905_8209_1_17 ec99905_8209_1_151 ec99905_8209_1_282 (ec99905_8209_1_1428 e)) (ec99905_8209_1_1061 e ec99905_8209_1_446 ec99905_8209_1_368 (nat_lit 64) (ec99905_8209_1_1047 e ec99905_8209_1_62 ec99905_8209_1_446 ec99905_8209_1_529 (ec99905_8209_1_1381 e)))) (ec99905_8209_1_1055 e ec99905_8209_1_118 (ec99905_8209_1_546 e) ec99905_8209_1_801 (ec99905_8209_1_1057 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_8209_1_1066 e ec99905_8209_1_807 ec99905_8209_1_785 Bool.true Bool.true (ec99905_8209_1_1066 e ec99905_8209_1_404 ec99905_8209_1_648 Bool.false Bool.true (ec99905_8209_1_1068 e ec99905_8209_1_353 Bool.false (nat_lit 9) (ec99905_8209_1_1069 e ec99905_8209_1_151 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_319 (nat_lit 0) (ec99905_8209_1_1055 e ec99905_8209_1_17 ec99905_8209_1_151 ec99905_8209_1_282 (ec99905_8209_1_1428 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_8209_1_1046 e)) ec99905_8209_1_304)) (ec99905_8209_1_1068 e ec99905_8209_1_633 Bool.true (nat_lit 63) (ec99905_8209_1_1062 e ec99905_8209_1_515 ec99905_8209_1_174 ec99905_8209_1_396 ec99905_8209_1_324 (ec99905_8209_1_1067 e ec99905_8209_1_446 ec99905_8209_1_345 (nat_lit 10) (ec99905_8209_1_1055 e ec99905_8209_1_62 ec99905_8209_1_446 ec99905_8209_1_529 (ec99905_8209_1_1381 e))) (ec99905_8209_1_1061 e ec99905_8209_1_86 ec99905_8209_1_278 (nat_lit 7) (ec99905_8209_1_1464 e)) ec99905_8209_1_1494))) (ec99905_8209_1_1066 e ec99905_8209_1_649 ec99905_8209_1_370 Bool.false Bool.true (ec99905_8209_1_1068 e ec99905_8209_1_636 Bool.false (nat_lit 9) (ec99905_8209_1_1069 e ec99905_8209_1_161 (ec99905_8209_1_546 e) ec99905_8209_1_311 ec99905_8209_1_382 (ec99905_8209_1_1067 e ec99905_8209_1_86 ec99905_8209_1_291 (nat_lit 300) (ec99905_8209_1_1055 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640)) (ec99905_8209_1_1452 e))) (ec99905_8209_1_1047 e ec99905_8209_1_118 (ec99905_8209_1_546 e) ec99905_8209_1_801 (ec99905_8209_1_1057 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e) (Nat.add ec99905_8209_1_576 ec99905_8209_1_593) ec99905_8209_1_161 (ec99905_8209_1_546 e) (Nat.mul (nat_lit 300) ec99905_8209_1_193) (ec99905_8209_1_179 ec99905_8209_1_76) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8209_1_883 e) ec99905_8209_1_86 ec99905_8209_1_193 (nat_lit 300) (ec99905_8209_1_879 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216)) (ec99905_8209_1_1377 e))) (ec99905_8209_1_881 e ec99905_8209_1_76 (ec99905_8209_1_546 e) (ec99905_8209_1_527 e) (ec99905_8209_1_877 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8209_1_883 e) ec99905_8209_1_576 ec99905_8209_1_593 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8209_1_883 e) ec99905_8209_1_494 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8209_1_883 e) ec99905_8209_1_162 (ec99905_8209_1_152 e) ec99905_8209_1_274 ec99905_8209_1_265 (ec99905_8209_1_893 e ec99905_8209_1_86 ec99905_8209_1_221 (nat_lit 100) (ec99905_8209_1_881 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216)) (ec99905_8209_1_1377 e))) (ec99905_8209_1_879 e ec99905_8209_1_40 (ec99905_8209_1_152 e) ec99905_8209_1_251 (ec99905_8209_1_1256 e)) (ec99905_8209_1_1361 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_8209_1_883 e) (ec99905_8209_1_241 e) (ec99905_8209_1_546 e) ec99905_8209_1_323 ec99905_8209_1_309 (ec99905_8209_1_893 e (ec99905_8209_1_152 e) ec99905_8209_1_243 (nat_lit 3) (ec99905_8209_1_881 e ec99905_8209_1_40 (ec99905_8209_1_152 e) ec99905_8209_1_251 (ec99905_8209_1_1256 e))) (ec99905_8209_1_879 e ec99905_8209_1_76 (ec99905_8209_1_546 e) (ec99905_8209_1_527 e) (ec99905_8209_1_877 e)) (ec99905_8209_1_401 e)))))) (ec99905_8209_1_1068 e ec99905_8209_1_325 Bool.true (nat_lit 2551) (ec99905_8209_1_1062 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_86 (nat_lit 0) ec99905_8209_1_278 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8209_1_1046 e)) (ec99905_8209_1_1464 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec99905_8209_1_1620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1238 e) (Nat.add ec99905_8209_1_299 ec99905_8209_1_433) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8209_1_1238 e) ec99905_8209_1_299 ec99905_8209_1_433 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8209_1_1238 e) ec99905_8209_1_217 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8209_1_1238 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_885 e) (nat_lit 0) ec99905_8209_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8209_1_1238 e)) (ec99905_8209_1_1240 e (nat_lit 1) (ec99905_8209_1_885 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec99905_8209_1_1449 e)) (ec99905_8209_1_1604 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_8209_1_1238 e) (ec99905_8209_1_898 e) (ec99905_8209_1_1016 e) ec99905_8209_1_227 ec99905_8209_1_182 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8209_1_1238 e) (ec99905_8209_1_885 e) ec99905_8209_1_120 (nat_lit 4) (ec99905_8209_1_1239 e (nat_lit 1) (ec99905_8209_1_885 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec99905_8209_1_1449 e))) (ec99905_8209_1_1240 e ec99905_8209_1_27 (ec99905_8209_1_1016 e) (ec99905_8209_1_920 e) (ec99905_8209_1_1242 e)) (ec99905_8209_1_1356 e))

private theorem ec99905_8209_1_1621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (ec99905_8209_1_650 e) ec99905_8209_1_1034 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_1033 e) (ec99905_8209_1_650 e)) (Nat.add ec99905_8209_1_1017 ec99905_8209_1_1034) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1543 e (ec99905_8209_1_1033 e) (ec99905_8209_1_650 e) ec99905_8209_1_1017 ec99905_8209_1_1034 (ec99905_8209_1_1534 e ec99905_8209_1_714 (ec99905_8209_1_1033 e) (ec99905_8209_1_1518 e) (ec99905_8209_1_1601 e))

private theorem ec99905_8209_1_1622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_903 e) ec99905_8209_1_47) ec99905_8209_1_1128 → @Eq Real (ec99905_8209_1_1033 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_903 e) ec99905_8209_1_47) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1019 ec99905_8209_1_1128) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1544 e (ec99905_8209_1_1033 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_903 e) ec99905_8209_1_47) ec99905_8209_1_1019 ec99905_8209_1_1128 (ec99905_8209_1_1533 e ec99905_8209_1_714 (ec99905_8209_1_1033 e) (ec99905_8209_1_1518 e) (ec99905_8209_1_1601 e))

private theorem ec99905_8209_1_1623 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8209_1_480 e) ec99905_8209_1_154 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8209_1_480 e) ec99905_8209_1_154) (ec99905_8209_1_546 e) ec99905_8209_1_640 (ec99905_8209_1_87 (ec99905_8209_1_480 e) ec99905_8209_1_86 ((ec99905_8209_1_377 e).1 (ec99905_8209_1_796 e ec_h0))) (ec99905_8209_1_1619 e ec_h0)

private theorem ec99905_8209_1_1624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_8209_1_640 (ec99905_8209_1_563 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10640) ec99905_8209_1_207 (ec99905_8209_1_987 e) (Nat.add ec99905_8209_1_849 ec99905_8209_1_767) ec99905_8209_1_640 (ec99905_8209_1_563 e) (Nat.add ec99905_8209_1_362 ec99905_8209_1_434) (ec99905_8209_1_235 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_8209_1_1056 e) ec99905_8209_1_151 ec99905_8209_1_505 ec99905_8209_1_362 ec99905_8209_1_434 (ec99905_8209_1_1053 e ec99905_8209_1_55 ec99905_8209_1_151 (ec99905_8209_1_693 e) (ec99905_8209_1_1380 e)) (ec99905_8209_1_1064 e ec99905_8209_1_446 ec99905_8209_1_380 (nat_lit 64) (ec99905_8209_1_1053 e ec99905_8209_1_116 ec99905_8209_1_446 (ec99905_8209_1_824 e) (ec99905_8209_1_1052 e)))) (ec99905_8209_1_1048 e (nat_lit 1) (ec99905_8209_1_563 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10640)) (ec99905_8209_1_1455 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_8209_1_1065 e ec99905_8209_1_849 ec99905_8209_1_767 Bool.true Bool.true (ec99905_8209_1_1065 e ec99905_8209_1_440 ec99905_8209_1_674 Bool.false Bool.true (ec99905_8209_1_1060 e ec99905_8209_1_391 Bool.false (nat_lit 9) (ec99905_8209_1_1063 e ec99905_8209_1_151 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_346 (nat_lit 0) (ec99905_8209_1_1048 e ec99905_8209_1_55 ec99905_8209_1_151 (ec99905_8209_1_693 e) (ec99905_8209_1_1380 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_8209_1_1056 e)) ec99905_8209_1_304)) (ec99905_8209_1_1060 e ec99905_8209_1_661 Bool.true (nat_lit 63) (ec99905_8209_1_1058 e ec99905_8209_1_515 ec99905_8209_1_174 ec99905_8209_1_417 ec99905_8209_1_364 (ec99905_8209_1_1059 e ec99905_8209_1_446 ec99905_8209_1_390 (nat_lit 10) (ec99905_8209_1_1048 e ec99905_8209_1_116 ec99905_8209_1_446 (ec99905_8209_1_824 e) (ec99905_8209_1_1052 e))) (ec99905_8209_1_1064 e ec99905_8209_1_86 ec99905_8209_1_337 (nat_lit 7) (ec99905_8209_1_1456 e)) ec99905_8209_1_1494))) (ec99905_8209_1_1065 e ec99905_8209_1_621 ec99905_8209_1_407 Bool.false Bool.true (ec99905_8209_1_1060 e ec99905_8209_1_583 Bool.false (nat_lit 9) (ec99905_8209_1_1063 e ec99905_8209_1_175 (ec99905_8209_1_563 e) ec99905_8209_1_361 ec99905_8209_1_248 (ec99905_8209_1_1059 e ec99905_8209_1_86 ec99905_8209_1_308 (nat_lit 200) (ec99905_8209_1_1048 e ec99905_8209_1_4 ec99905_8209_1_86 (ec99905_8209_1_622 e) (ec99905_8209_1_1429 e))) (ec99905_8209_1_1053 e (nat_lit 1) (ec99905_8209_1_563 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10640)) (ec99905_8209_1_1455 e)) (ec99905_8209_1_1588 e ec_h0))) (ec99905_8209_1_1060 e ec99905_8209_1_350 Bool.true (nat_lit 1551) (ec99905_8209_1_1058 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_86 (nat_lit 0) ec99905_8209_1_337 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8209_1_1056 e)) (ec99905_8209_1_1456 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec99905_8209_1_1625 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_8209_1_154 (ec99905_8209_1_480 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_8209_1_480 e) ec99905_8209_1_154 (ec99905_8209_1_1623 e ec_h0)

private theorem ec99905_8209_1_1626 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8209_1_495 e) ec99905_8209_1_154 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8209_1_495 e) ec99905_8209_1_154) (ec99905_8209_1_563 e) ec99905_8209_1_640 (ec99905_8209_1_87 (ec99905_8209_1_495 e) ec99905_8209_1_86 ((ec99905_8209_1_376 e).1 (ec99905_8209_1_796 e ec_h0))) (ec99905_8209_1_1624 e ec_h0)

private theorem ec99905_8209_1_1627 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_8209_1_154 (ec99905_8209_1_495 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_8209_1_495 e) ec99905_8209_1_154 (ec99905_8209_1_1626 e ec_h0)

private theorem ec99905_8209_1_1628 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1363 e) (Nat.add ec99905_8209_1_853 ec99905_8209_1_812) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1371 e ec99905_8209_1_853 ec99905_8209_1_812 Bool.false Bool.false (ec99905_8209_1_1375 e ec99905_8209_1_833 Bool.false (nat_lit 1199) (ec99905_8209_1_1370 e (ec99905_8209_1_546 e) (ec99905_8209_1_241 e) ec99905_8209_1_645 ec99905_8209_1_497 (ec99905_8209_1_1368 e ec99905_8209_1_348 (ec99905_8209_1_546 e) (ec99905_8209_1_1293 e) (ec99905_8209_1_1365 e)) (ec99905_8209_1_1372 e (ec99905_8209_1_152 e) ec99905_8209_1_457 (nat_lit 3) (ec99905_8209_1_1590 e)) (ec99905_8209_1_401 e))) (ec99905_8209_1_1375 e ec99905_8209_1_787 Bool.false (nat_lit 99) (ec99905_8209_1_1373 e (ec99905_8209_1_240 e) (ec99905_8209_1_556 e) ec99905_8209_1_503 ec99905_8209_1_594 (ec99905_8209_1_1374 e (ec99905_8209_1_152 e) ec99905_8209_1_459 (nat_lit 50) (ec99905_8209_1_1368 e ec99905_8209_1_34 (ec99905_8209_1_152 e) ec99905_8209_1_292 (ec99905_8209_1_1587 e))) (ec99905_8209_1_1369 e ec99905_8209_1_201 (ec99905_8209_1_556 e) (ec99905_8209_1_1087 e) (ec99905_8209_1_1527 e)) (ec99905_8209_1_403 e)))

private theorem ec99905_8209_1_1629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8209_1_732) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1423 e ec99905_8209_1_732 Bool.false (nat_lit 3) (ec99905_8209_1_1618 e)

private theorem ec99905_8209_1_1630 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1363 e) (Nat.add ec99905_8209_1_775 ec99905_8209_1_874) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1371 e ec99905_8209_1_775 ec99905_8209_1_874 Bool.true Bool.false (ec99905_8209_1_1375 e ec99905_8209_1_746 Bool.true (nat_lit 2) (ec99905_8209_1_1376 e ec99905_8209_1_484 ec99905_8209_1_165 ec99905_8209_1_560 ec99905_8209_1_470 (ec99905_8209_1_1374 e ec99905_8209_1_446 ec99905_8209_1_488 (nat_lit 100) (ec99905_8209_1_1368 e ec99905_8209_1_81 ec99905_8209_1_446 (ec99905_8209_1_522 e) (ec99905_8209_1_1585 e))) (ec99905_8209_1_1372 e ec99905_8209_1_86 ec99905_8209_1_432 (nat_lit 70) (ec99905_8209_1_1593 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec99905_8209_1_1375 e ec99905_8209_1_863 Bool.false (nat_lit 1399) (ec99905_8209_1_1373 e ec99905_8209_1_424 ec99905_8209_1_478 ec99905_8209_1_629 ec99905_8209_1_612 (ec99905_8209_1_1368 e ec99905_8209_1_329 ec99905_8209_1_424 (ec99905_8209_1_1244 e) (ec99905_8209_1_1475 e)) (ec99905_8209_1_1369 e ec99905_8209_1_285 ec99905_8209_1_478 (ec99905_8209_1_1165 e) (ec99905_8209_1_1502 e)) ec99905_8209_1_443))

private theorem ec99905_8209_1_1631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1116 e) (Nat.add ec99905_8209_1_275 ec99905_8209_1_318) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1121 e ec99905_8209_1_169 (ec99905_8209_1_694 e) ec99905_8209_1_275 ec99905_8209_1_318 (ec99905_8209_1_1117 e ec99905_8209_1_86 ec99905_8209_1_214 (nat_lit 24117248) (ec99905_8209_1_1114 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6322192121860)) (ec99905_8209_1_1445 e))) (ec99905_8209_1_1115 e ec99905_8209_1_52 (ec99905_8209_1_694 e) (ec99905_8209_1_822 e) (ec99905_8209_1_1112 e)) (ec99905_8209_1_1615 e ec_h0)

private theorem ec99905_8209_1_1632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1116 e) (Nat.mul (Nat.succ (nat_lit 65535)) ec99905_8209_1_553) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8209_1_1116 e) ec99905_8209_1_553 Bool.true (nat_lit 65535) (ec99905_8209_1_1631 e ec_h0)

private theorem ec99905_8209_1_1633 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) ec99905_8209_1_786 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_749 ec99905_8209_1_786) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1424 e ec99905_8209_1_749 ec99905_8209_1_786 Bool.false Bool.false (ec99905_8209_1_1629 e)

private theorem ec99905_8209_1_1634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_1016 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_105 (ec99905_8209_1_1230 e) ec99905_8209_1_641 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_1016 e) (nat_lit 0) ec99905_8209_1_200 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_8209_1_1238 e)) (ec99905_8209_1_1239 e ec99905_8209_1_27 (ec99905_8209_1_1016 e) (ec99905_8209_1_920 e) (ec99905_8209_1_1242 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_8209_1_1620 e)

private theorem ec99905_8209_1_1635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1116 e) ec99905_8209_1_676 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1116 e) (Nat.add ec99905_8209_1_597 ec99905_8209_1_676) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8209_1_1116 e) ec99905_8209_1_597 ec99905_8209_1_676 Bool.true Bool.true (ec99905_8209_1_1632 e ec_h0)

private theorem ec99905_8209_1_1636 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec99905_8209_1_1016 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 5)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec99905_8209_1_678 e))) → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_1016 e)) ec99905_8209_1_72) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_678 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.ratioLe Bool.false Bool.false Bool.false (ec99905_8209_1_1016 e) (ec99905_8209_1_678 e) (nat_lit 1) (nat_lit 5) ec99905_8209_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.chargeInv Bool.false (nat_lit 5) (nat_lit 1) ((by decide +kernel))) (ec99905_8209_1_1634 e)

private theorem ec99905_8209_1_1637 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_480 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 ec99905_8209_1_692) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1533 e ec99905_8209_1_692 (ec99905_8209_1_480 e) (ec99905_8209_1_1515 e) (ec99905_8209_1_1605 e)

private theorem ec99905_8209_1_1638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (ec99905_8209_1_480 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 ec99905_8209_1_692) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e ec99905_8209_1_692 (ec99905_8209_1_480 e) (ec99905_8209_1_1515 e) (ec99905_8209_1_1605 e)

private theorem ec99905_8209_1_1639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_692 (ec99905_8209_1_1515 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_692 (ec99905_8209_1_480 e) (ec99905_8209_1_1515 e) (ec99905_8209_1_1605 e)

private theorem ec99905_8209_1_1640 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1292 e) (Nat.add ec99905_8209_1_752 ec99905_8209_1_897) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1324 e ec99905_8209_1_752 ec99905_8209_1_897 Bool.false Bool.true (ec99905_8209_1_1319 e ec99905_8209_1_730 Bool.false (nat_lit 1174) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8209_1_1292 e) ec99905_8209_1_478 (ec99905_8209_1_152 e) ec99905_8209_1_545 ec99905_8209_1_436 (ec99905_8209_1_1290 e ec99905_8209_1_219 ec99905_8209_1_478 (ec99905_8209_1_996 e) (ec99905_8209_1_1487 e)) (ec99905_8209_1_1554 e) (ec99905_8209_1_795 e ec_h0))) (ec99905_8209_1_1324 e ec99905_8209_1_477 ec99905_8209_1_717 Bool.true Bool.true (ec99905_8209_1_1319 e ec99905_8209_1_418 Bool.true (nat_lit 117429) (ec99905_8209_1_1320 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_86 (nat_lit 0) ec99905_8209_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8209_1_1292 e)) (ec99905_8209_1_1582 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec99905_8209_1_1320 e ec99905_8209_1_484 ec99905_8209_1_165 ec99905_8209_1_486 ec99905_8209_1_419 (ec99905_8209_1_1322 e ec99905_8209_1_446 ec99905_8209_1_464 (nat_lit 100) (ec99905_8209_1_1290 e ec99905_8209_1_67 ec99905_8209_1_446 (ec99905_8209_1_528 e) (ec99905_8209_1_1521 e))) (ec99905_8209_1_1311 e ec99905_8209_1_86 ec99905_8209_1_398 (nat_lit 70) (ec99905_8209_1_1582 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))

private theorem ec99905_8209_1_1641 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (ec99905_8209_1_566 e) ec99905_8209_1_1124 → @Eq Real (ec99905_8209_1_673 e) (ec99905_8209_1_566 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1108 ec99905_8209_1_1124) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1575 e (ec99905_8209_1_673 e) (ec99905_8209_1_566 e) ec99905_8209_1_1108 ec99905_8209_1_1124 (ec99905_8209_1_1611 e)

private theorem ec99905_8209_1_1642 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1292 e) ec99905_8209_1_1326 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1292 e) (Nat.add ec99905_8209_1_1122 ec99905_8209_1_1326) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1324 e ec99905_8209_1_1122 ec99905_8209_1_1326 Bool.true Bool.false (ec99905_8209_1_1640 e ec_h0)

private theorem ec99905_8209_1_1643 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1287 e) (Nat.add ec99905_8209_1_945 ec99905_8209_1_1102) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1317 e ec99905_8209_1_945 ec99905_8209_1_1102 Bool.true Bool.true (ec99905_8209_1_1317 e ec99905_8209_1_797 ec99905_8209_1_526 Bool.false Bool.true (ec99905_8209_1_1315 e ec99905_8209_1_770 Bool.false (nat_lit 1199) (ec99905_8209_1_1312 e ec99905_8209_1_478 (ec99905_8209_1_152 e) ec99905_8209_1_578 ec99905_8209_1_466 (ec99905_8209_1_1297 e ec99905_8209_1_281 ec99905_8209_1_478 (ec99905_8209_1_1136 e) (ec99905_8209_1_1461 e)) (ec99905_8209_1_1546 e) (ec99905_8209_1_795 e ec_h0))) (ec99905_8209_1_1315 e ec99905_8209_1_469 Bool.true (nat_lit 119929) (ec99905_8209_1_1305 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_86 (nat_lit 0) ec99905_8209_1_425 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8209_1_1287 e)) (ec99905_8209_1_1559 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec99905_8209_1_1317 e ec99905_8209_1_744 ec99905_8209_1_855 Bool.true Bool.false (ec99905_8209_1_1305 e ec99905_8209_1_484 ec99905_8209_1_165 ec99905_8209_1_535 ec99905_8209_1_454 (ec99905_8209_1_1316 e ec99905_8209_1_446 ec99905_8209_1_483 (nat_lit 100) (ec99905_8209_1_1297 e ec99905_8209_1_117 ec99905_8209_1_446 (ec99905_8209_1_827 e) (ec99905_8209_1_1505 e))) (ec99905_8209_1_1321 e ec99905_8209_1_86 ec99905_8209_1_425 (nat_lit 70) (ec99905_8209_1_1559 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec99905_8209_1_1315 e ec99905_8209_1_832 Bool.false (nat_lit 1199) (ec99905_8209_1_1323 e ec99905_8209_1_424 ec99905_8209_1_478 ec99905_8209_1_615 ec99905_8209_1_587 (ec99905_8209_1_1297 e ec99905_8209_1_310 ec99905_8209_1_424 (ec99905_8209_1_1207 e) (ec99905_8209_1_1303 e)) (ec99905_8209_1_1289 e ec99905_8209_1_281 ec99905_8209_1_478 (ec99905_8209_1_1136 e) (ec99905_8209_1_1461 e)) ec99905_8209_1_443)))

private theorem ec99905_8209_1_1644 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1301 e) (Nat.add ec99905_8209_1_947 ec99905_8209_1_1110) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1313 e ec99905_8209_1_947 ec99905_8209_1_1110 Bool.true Bool.true (ec99905_8209_1_1313 e ec99905_8209_1_802 ec99905_8209_1_524 Bool.false Bool.true (ec99905_8209_1_1310 e ec99905_8209_1_769 Bool.false (nat_lit 4799) (ec99905_8209_1_1314 e ec99905_8209_1_478 (ec99905_8209_1_152 e) ec99905_8209_1_592 ec99905_8209_1_474 (ec99905_8209_1_1295 e ec99905_8209_1_258 ec99905_8209_1_478 (ec99905_8209_1_1135 e) (ec99905_8209_1_1459 e)) (ec99905_8209_1_1548 e) (ec99905_8209_1_795 e ec_h0))) (ec99905_8209_1_1310 e ec99905_8209_1_468 Bool.true (nat_lit 479789) (ec99905_8209_1_1307 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_86 (nat_lit 0) ec99905_8209_1_428 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8209_1_1301 e)) (ec99905_8209_1_1558 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec99905_8209_1_1313 e ec99905_8209_1_774 ec99905_8209_1_854 Bool.true Bool.false (ec99905_8209_1_1310 e ec99905_8209_1_741 Bool.true (nat_lit 2) (ec99905_8209_1_1307 e ec99905_8209_1_484 ec99905_8209_1_165 ec99905_8209_1_567 ec99905_8209_1_452 (ec99905_8209_1_1309 e ec99905_8209_1_446 ec99905_8209_1_482 (nat_lit 100) (ec99905_8209_1_1295 e ec99905_8209_1_141 ec99905_8209_1_446 (ec99905_8209_1_826 e) (ec99905_8209_1_1506 e))) (ec99905_8209_1_1306 e ec99905_8209_1_86 ec99905_8209_1_428 (nat_lit 70) (ec99905_8209_1_1558 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec99905_8209_1_1310 e ec99905_8209_1_839 Bool.false (nat_lit 4799) (ec99905_8209_1_1318 e ec99905_8209_1_424 ec99905_8209_1_478 ec99905_8209_1_608 ec99905_8209_1_585 (ec99905_8209_1_1295 e ec99905_8209_1_322 ec99905_8209_1_424 (ec99905_8209_1_1209 e) (ec99905_8209_1_1296 e)) (ec99905_8209_1_1299 e ec99905_8209_1_258 ec99905_8209_1_478 (ec99905_8209_1_1135 e) (ec99905_8209_1_1459 e)) ec99905_8209_1_443)))

private theorem ec99905_8209_1_1645 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec99905_8209_1_480 e))) (Nat.mul (nat_lit 16) ec99905_8209_1_1006) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1537 e (ec99905_8209_1_480 e) ec99905_8209_1_1006 (nat_lit 16) (ec99905_8209_1_1637 e)

private theorem ec99905_8209_1_1646 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_8209_1_480 e)) (Nat.mul (nat_lit 2) ec99905_8209_1_1008) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1542 e (ec99905_8209_1_480 e) ec99905_8209_1_1008 (nat_lit 2) (ec99905_8209_1_1638 e)

private theorem ec99905_8209_1_1647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8209_1_715 e) (ec99905_8209_1_756 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_630 ec99905_8209_1_743) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1426 e (ec99905_8209_1_715 e) (ec99905_8209_1_756 e) ec99905_8209_1_630 ec99905_8209_1_743 (ec99905_8209_1_1427 e (ec99905_8209_1_694 e) ec99905_8209_1_609 (nat_lit 65536) (ec99905_8209_1_1417 e ec99905_8209_1_259 (ec99905_8209_1_694 e) (ec99905_8209_1_1358 e) (ec99905_8209_1_1553 e))) (ec99905_8209_1_1610 e)

private theorem ec99905_8209_1_1648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1116 e) (Nat.add ec99905_8209_1_597 ec99905_8209_1_676) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1635 e ec_h0 (ec99905_8209_1_1121 e (ec99905_8209_1_715 e) (ec99905_8209_1_756 e) ec99905_8209_1_356 ec99905_8209_1_517 (ec99905_8209_1_1117 e (ec99905_8209_1_694 e) ec99905_8209_1_321 (nat_lit 65536) (ec99905_8209_1_1114 e ec99905_8209_1_52 (ec99905_8209_1_694 e) (ec99905_8209_1_822 e) (ec99905_8209_1_1112 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_8209_1_1116 e) (ec99905_8209_1_678 e) ec99905_8209_1_160 ec99905_8209_1_294 ec99905_8209_1_271 (ec99905_8209_1_1115 e ec99905_8209_1_6 (ec99905_8209_1_678 e) ec99905_8209_1_295 (ec99905_8209_1_1395 e)) (ec99905_8209_1_1148 e (nat_lit 1048576) (ec99905_8209_1_1463 e))) (ec99905_8209_1_1137 e))

private theorem ec99905_8209_1_1649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_630 ec99905_8209_1_743) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1647 e (ec99905_8209_1_1137 e)

private theorem ec99905_8209_1_1650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1287 e) ec99905_8209_1_1335 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1287 e) (Nat.add ec99905_8209_1_1260 ec99905_8209_1_1335) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1317 e ec99905_8209_1_1260 ec99905_8209_1_1335 Bool.true Bool.false (ec99905_8209_1_1643 e ec_h0)

private theorem ec99905_8209_1_1651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (ec99905_8209_1_694 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_789) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_789 (ec99905_8209_1_694 e) (ec99905_8209_1_1530 e) (ec99905_8209_1_1613 e)

private theorem ec99905_8209_1_1652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_694 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_789) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_789 (ec99905_8209_1_694 e) (ec99905_8209_1_1530 e) (ec99905_8209_1_1613 e)

private theorem ec99905_8209_1_1653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_789 (ec99905_8209_1_1530 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_789 (ec99905_8209_1_694 e) (ec99905_8209_1_1530 e) (ec99905_8209_1_1613 e)

private theorem ec99905_8209_1_1654 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1301 e) ec99905_8209_1_1336 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1301 e) (Nat.add ec99905_8209_1_1264 ec99905_8209_1_1336) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1313 e ec99905_8209_1_1264 ec99905_8209_1_1336 Bool.true Bool.false (ec99905_8209_1_1644 e ec_h0)

private theorem ec99905_8209_1_1655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_885 e) (ec99905_8209_1_850 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_462 ec99905_8209_1_760) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1425 e (ec99905_8209_1_885 e) (ec99905_8209_1_850 e) ec99905_8209_1_462 ec99905_8209_1_760 (ec99905_8209_1_1417 e ec99905_8209_1_33 (ec99905_8209_1_885 e) ec99905_8209_1_267 (ec99905_8209_1_1599 e)) (ec99905_8209_1_1439 e ec99905_8209_1_411 ec99905_8209_1_565 ec99905_8209_1_496 (ec99905_8209_1_1597 e) (ec99905_8209_1_1415 e ec99905_8209_1_70 ec99905_8209_1_411 (ec99905_8209_1_967 e) (ec99905_8209_1_1596 e)))

private theorem ec99905_8209_1_1656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_462 ec99905_8209_1_760) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1655 e (ec99905_8209_1_851 e)

private theorem ec99905_8209_1_1657 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) ec99905_8209_1_518 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_956 ec99905_8209_1_518) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1424 e ec99905_8209_1_956 ec99905_8209_1_518 Bool.true Bool.true (ec99905_8209_1_1649 e)

private theorem ec99905_8209_1_1658 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8209_1_925) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1423 e ec99905_8209_1_925 Bool.false (nat_lit 3) (ec99905_8209_1_1656 e)

private theorem ec99905_8209_1_1659 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (ec99905_8209_1_762 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 ec99905_8209_1_677) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e ec99905_8209_1_677 (ec99905_8209_1_762 e) (ec99905_8209_1_1510 e) (ec99905_8209_1_1639 e)

private theorem ec99905_8209_1_1660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_677 (ec99905_8209_1_1510 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_677 (ec99905_8209_1_762 e) (ec99905_8209_1_1510 e) (ec99905_8209_1_1639 e)

private theorem ec99905_8209_1_1661 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_762 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 ec99905_8209_1_677) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1533 e ec99905_8209_1_677 (ec99905_8209_1_762 e) (ec99905_8209_1_1510 e) (ec99905_8209_1_1639 e)

private theorem ec99905_8209_1_1662 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1292 e) (Nat.add ec99905_8209_1_1097 ec99905_8209_1_1079) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1324 e ec99905_8209_1_1097 ec99905_8209_1_1079 Bool.false Bool.false (ec99905_8209_1_1324 e ec99905_8209_1_825 ec99905_8209_1_777 Bool.false Bool.false (ec99905_8209_1_1319 e ec99905_8209_1_808 Bool.false (nat_lit 1174) (ec99905_8209_1_1304 e ec99905_8209_1_424 ec99905_8209_1_478 ec99905_8209_1_591 ec99905_8209_1_544 (ec99905_8209_1_1290 e ec99905_8209_1_284 ec99905_8209_1_424 (ec99905_8209_1_1132 e) (ec99905_8209_1_1460 e)) (ec99905_8209_1_1294 e ec99905_8209_1_219 ec99905_8209_1_478 (ec99905_8209_1_996 e) (ec99905_8209_1_1487 e)) ec99905_8209_1_443)) (ec99905_8209_1_1319 e ec99905_8209_1_742 Bool.false (nat_lit 1174) (ec99905_8209_1_1304 e ec99905_8209_1_162 ec99905_8209_1_424 ec99905_8209_1_415 ec99905_8209_1_579 (ec99905_8209_1_1322 e ec99905_8209_1_86 ec99905_8209_1_394 (nat_lit 100) (ec99905_8209_1_1290 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 485000)) (ec99905_8209_1_1555 e))) (ec99905_8209_1_1294 e ec99905_8209_1_284 ec99905_8209_1_424 (ec99905_8209_1_1132 e) (ec99905_8209_1_1460 e)) ec99905_8209_1_635))) (ec99905_8209_1_1324 e ec99905_8209_1_813 ec99905_8209_1_751 Bool.false Bool.false (ec99905_8209_1_1319 e ec99905_8209_1_782 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_8209_1_1292 e) (ec99905_8209_1_546 e) (ec99905_8209_1_241 e) ec99905_8209_1_611 ec99905_8209_1_460 (ec99905_8209_1_1290 e ec99905_8209_1_314 (ec99905_8209_1_546 e) (ec99905_8209_1_1199 e) (ec99905_8209_1_1298 e)) (ec99905_8209_1_1311 e (ec99905_8209_1_152 e) ec99905_8209_1_436 (nat_lit 3) (ec99905_8209_1_1554 e)) (ec99905_8209_1_401 e))) (ec99905_8209_1_1319 e ec99905_8209_1_735 Bool.false (nat_lit 24) (ec99905_8209_1_1304 e (ec99905_8209_1_240 e) (ec99905_8209_1_556 e) ec99905_8209_1_475 ec99905_8209_1_514 (ec99905_8209_1_1322 e (ec99905_8209_1_152 e) ec99905_8209_1_430 (nat_lit 50) (ec99905_8209_1_1290 e ec99905_8209_1_0 (ec99905_8209_1_152 e) ec99905_8209_1_245 (ec99905_8209_1_1545 e))) (ec99905_8209_1_1294 e ec99905_8209_1_119 (ec99905_8209_1_556 e) (ec99905_8209_1_799 e) (ec99905_8209_1_1504 e)) (ec99905_8209_1_403 e))))

private theorem ec99905_8209_1_1663 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) ec99905_8209_1_875 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_939 ec99905_8209_1_875) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1424 e ec99905_8209_1_939 ec99905_8209_1_875 Bool.false Bool.false (ec99905_8209_1_1658 e)

private theorem ec99905_8209_1_1664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_8209_1_158 (ec99905_8209_1_678 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e) (Nat.add ec99905_8209_1_597 ec99905_8209_1_676) ec99905_8209_1_158 (ec99905_8209_1_678 e) (Nat.mul (nat_lit 1580546916352) ec99905_8209_1_222) (ec99905_8209_1_173 ec99905_8209_1_6) (ec99905_8209_1_1148 e (nat_lit 1580546916352) (ec99905_8209_1_1463 e)) (ec99905_8209_1_1114 e ec99905_8209_1_6 (ec99905_8209_1_678 e) ec99905_8209_1_295 (ec99905_8209_1_1395 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_8209_1_1648 e ec_h0)

private theorem ec99905_8209_1_1665 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (ec99905_8209_1_489 e) ec99905_8209_1_862 → @LT.lt Real Real.instLT (ec99905_8209_1_537 e) (ec99905_8209_1_489 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1022 ec99905_8209_1_862) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1536 e (ec99905_8209_1_537 e) (ec99905_8209_1_489 e) ec99905_8209_1_1022 ec99905_8209_1_862 (ec99905_8209_1_1645 e)

private theorem ec99905_8209_1_1666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_1033 e) (ec99905_8209_1_650 e)) (Nat.add ec99905_8209_1_1017 ec99905_8209_1_1034) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1621 e (ec99905_8209_1_1534 e ec99905_8209_1_734 (ec99905_8209_1_650 e) (ec99905_8209_1_1526 e) (ec99905_8209_1_1535 e))

private theorem ec99905_8209_1_1667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1013 e) (Nat.add ec99905_8209_1_293 ec99905_8209_1_312) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1023 e ec99905_8209_1_158 (ec99905_8209_1_678 e) ec99905_8209_1_293 ec99905_8209_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8209_1_1013 e) ec99905_8209_1_86 ec99905_8209_1_205 (nat_lit 1580546916352) (ec99905_8209_1_1014 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6322187665416)) (ec99905_8209_1_1407 e))) (ec99905_8209_1_1015 e ec99905_8209_1_79 (ec99905_8209_1_678 e) ec99905_8209_1_653 (ec99905_8209_1_1012 e)) (ec99905_8209_1_1664 e ec_h0)

private theorem ec99905_8209_1_1668 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (ec99905_8209_1_673 e) ec99905_8209_1_1109 → @Eq Real (ec99905_8209_1_694 e) (ec99905_8209_1_673 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1103 ec99905_8209_1_1109) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1575 e (ec99905_8209_1_694 e) (ec99905_8209_1_673 e) ec99905_8209_1_1103 ec99905_8209_1_1109 (ec99905_8209_1_1652 e)

private theorem ec99905_8209_1_1669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1013 e) ec99905_8209_1_344 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1013 e) (Nat.add ec99905_8209_1_558 ec99905_8209_1_344) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1018 e ec99905_8209_1_558 ec99905_8209_1_344 Bool.true Bool.true (ec99905_8209_1_1667 e ec_h0)

private theorem ec99905_8209_1_1670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (ec99905_8209_1_534 e) ec99905_8209_1_1024 → @Eq Real (ec99905_8209_1_762 e) (ec99905_8209_1_534 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_997 ec99905_8209_1_1024) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1544 e (ec99905_8209_1_762 e) (ec99905_8209_1_534 e) ec99905_8209_1_997 ec99905_8209_1_1024 (ec99905_8209_1_1661 e)

private theorem ec99905_8209_1_1671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1013 e) (Nat.add ec99905_8209_1_558 ec99905_8209_1_344) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1669 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8209_1_1013 e) ec99905_8209_1_255 Bool.true (nat_lit 1580546916349) (ec99905_8209_1_1023 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_86 (nat_lit 0) ec99905_8209_1_194 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8209_1_1013 e)) (ec99905_8209_1_1442 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec99905_8209_1_1672 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8209_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_772) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_772 ec99905_8209_1_50 (ec99905_8209_1_1528 e) (ec99905_8209_1_1653 e)

private theorem ec99905_8209_1_1673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_772 (ec99905_8209_1_1528 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_772 ec99905_8209_1_50 (ec99905_8209_1_1528 e) (ec99905_8209_1_1653 e)

private theorem ec99905_8209_1_1674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) ec99905_8209_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_772) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_772 ec99905_8209_1_50 (ec99905_8209_1_1528 e) (ec99905_8209_1_1653 e)

private theorem ec99905_8209_1_1675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_665 (ec99905_8209_1_1507 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_665 (ec99905_8209_1_604 e) (ec99905_8209_1_1507 e) (ec99905_8209_1_1660 e)

private theorem ec99905_8209_1_1676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_604 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 ec99905_8209_1_665) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1533 e ec99905_8209_1_665 (ec99905_8209_1_604 e) (ec99905_8209_1_1507 e) (ec99905_8209_1_1660 e)

private theorem ec99905_8209_1_1677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (ec99905_8209_1_604 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 ec99905_8209_1_665) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e ec99905_8209_1_665 (ec99905_8209_1_604 e) (ec99905_8209_1_1507 e) (ec99905_8209_1_1660 e)

private theorem ec99905_8209_1_1678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_467 ec99905_8209_1_642) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1426 e ec99905_8209_1_154 (ec99905_8209_1_495 e) ec99905_8209_1_467 ec99905_8209_1_642 (ec99905_8209_1_1427 e ec99905_8209_1_86 ec99905_8209_1_421 (nat_lit 18446744073709551616) (ec99905_8209_1_1417 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9671406556917033398698040)) (ec99905_8209_1_1600 e))) (ec99905_8209_1_1415 e ec99905_8209_1_354 (ec99905_8209_1_495 e) (ec99905_8209_1_1402 e) (ec99905_8209_1_1416 e)) (ec99905_8209_1_1627 e ec_h0)

private theorem ec99905_8209_1_1679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1013 e) (Nat.add ec99905_8209_1_504 ec99905_8209_1_684) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1018 e ec99905_8209_1_504 ec99905_8209_1_684 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8209_1_1013 e) ec99905_8209_1_411 ec99905_8209_1_163 ec99905_8209_1_273 ec99905_8209_1_298 (ec99905_8209_1_1014 e ec99905_8209_1_36 ec99905_8209_1_411 ec99905_8209_1_280 (ec99905_8209_1_1360 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8209_1_1013 e) ec99905_8209_1_86 ec99905_8209_1_194 (nat_lit 2) (ec99905_8209_1_1442 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec99905_8209_1_411 ec99905_8209_1_163 ec99905_8209_1_625)) (ec99905_8209_1_1671 e ec_h0)

private theorem ec99905_8209_1_1680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.mul (Nat.succ (nat_lit 131071)) ec99905_8209_1_823) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1423 e ec99905_8209_1_823 Bool.true (nat_lit 131071) (ec99905_8209_1_1678 e ec_h0)

private theorem ec99905_8209_1_1681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec99905_8209_1_411 (ec99905_8209_1_678 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e) (Nat.add ec99905_8209_1_504 ec99905_8209_1_684) ec99905_8209_1_411 (ec99905_8209_1_678 e) (ec99905_8209_1_157 ec99905_8209_1_36) (ec99905_8209_1_147 ec99905_8209_1_79) (ec99905_8209_1_1015 e ec99905_8209_1_36 ec99905_8209_1_411 ec99905_8209_1_280 (ec99905_8209_1_1360 e)) (ec99905_8209_1_1014 e ec99905_8209_1_79 (ec99905_8209_1_678 e) ec99905_8209_1_653 (ec99905_8209_1_1012 e)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec99905_8209_1_1679 e ec_h0)

private theorem ec99905_8209_1_1682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_8209_1_50) (Nat.mul (nat_lit 1) ec99905_8209_1_1098) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1574 e ec99905_8209_1_50 ec99905_8209_1_1098 (nat_lit 1) (ec99905_8209_1_1674 e)

private theorem ec99905_8209_1_1683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (ec99905_8209_1_575 e) ec99905_8209_1_788 → @Eq Real (ec99905_8209_1_604 e) (ec99905_8209_1_575 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_981 ec99905_8209_1_788) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1544 e (ec99905_8209_1_604 e) (ec99905_8209_1_575 e) ec99905_8209_1_981 ec99905_8209_1_788 (ec99905_8209_1_1676 e)

private theorem ec99905_8209_1_1684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) ec99905_8209_1_446 ec99905_8209_1_890 → @Eq Real ec99905_8209_1_50 ec99905_8209_1_446 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1100 ec99905_8209_1_890) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1575 e ec99905_8209_1_50 ec99905_8209_1_446 ec99905_8209_1_1100 ec99905_8209_1_890 (ec99905_8209_1_1672 e)

private theorem ec99905_8209_1_1685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1185 e) (Nat.add ec99905_8209_1_246 ec99905_8209_1_331) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8209_1_1185 e) ec99905_8209_1_411 (ec99905_8209_1_678 e) ec99905_8209_1_246 ec99905_8209_1_331 (ec99905_8209_1_1189 e ec99905_8209_1_31 ec99905_8209_1_411 (ec99905_8209_1_918 e) (ec99905_8209_1_1434 e)) (ec99905_8209_1_1432 e) (ec99905_8209_1_1681 e ec_h0)

private theorem ec99905_8209_1_1686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_673 e) (ec99905_8209_1_566 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1108 ec99905_8209_1_1124) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1641 e (ec99905_8209_1_1574 e (ec99905_8209_1_495 e) ec99905_8209_1_1120 (nat_lit 2) (ec99905_8209_1_1566 e ec99905_8209_1_819 (ec99905_8209_1_495 e) (ec99905_8209_1_1552 e) (ec99905_8209_1_1565 e)))

private theorem ec99905_8209_1_1687 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1108 ec99905_8209_1_1124) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1686 e (ec99905_8209_1_1076 e)

private theorem ec99905_8209_1_1688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_939 ec99905_8209_1_875) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1663 e (ec99905_8209_1_1423 e ec99905_8209_1_860 Bool.false (nat_lit 65535) (ec99905_8209_1_1422 e (ec99905_8209_1_673 e) (ec99905_8209_1_694 e) ec99905_8209_1_628 ec99905_8209_1_599 (ec99905_8209_1_1417 e ec99905_8209_1_307 (ec99905_8209_1_673 e) (ec99905_8209_1_1393 e) (ec99905_8209_1_1501 e)) (ec99905_8209_1_1415 e ec99905_8209_1_259 (ec99905_8209_1_694 e) (ec99905_8209_1_1358 e) (ec99905_8209_1_1553 e)) (ec99905_8209_1_682 e)))

private theorem ec99905_8209_1_1689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_956 ec99905_8209_1_518) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1657 e (ec99905_8209_1_1423 e ec99905_8209_1_455 Bool.true (nat_lit 2417851639229258348363767) (ec99905_8209_1_1426 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_86 (nat_lit 0) ec99905_8209_1_414 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8209_1_1418 e)) (ec99905_8209_1_1602 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec99905_8209_1_1690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_749 ec99905_8209_1_786) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1633 e (ec99905_8209_1_1425 e (ec99905_8209_1_1016 e) (ec99905_8209_1_898 e) ec99905_8209_1_586 ec99905_8209_1_498 (ec99905_8209_1_1417 e ec99905_8209_1_188 (ec99905_8209_1_1016 e) (ec99905_8209_1_1203 e) (ec99905_8209_1_1586 e)) (ec99905_8209_1_1421 e (ec99905_8209_1_885 e) ec99905_8209_1_461 (nat_lit 4) (ec99905_8209_1_1415 e ec99905_8209_1_33 (ec99905_8209_1_885 e) ec99905_8209_1_267 (ec99905_8209_1_1599 e))) (ec99905_8209_1_1356 e))

private theorem ec99905_8209_1_1691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (ec99905_8209_1_1157 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 ec99905_8209_1_654) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e ec99905_8209_1_654 (ec99905_8209_1_1157 e) (ec99905_8209_1_1498 e) (ec99905_8209_1_1675 e)

private theorem ec99905_8209_1_1692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_1157 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 ec99905_8209_1_654) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1533 e ec99905_8209_1_654 (ec99905_8209_1_1157 e) (ec99905_8209_1_1498 e) (ec99905_8209_1_1675 e)

private theorem ec99905_8209_1_1693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_654 (ec99905_8209_1_1498 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_654 (ec99905_8209_1_1157 e) (ec99905_8209_1_1498 e) (ec99905_8209_1_1675 e)

private theorem ec99905_8209_1_1694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1363 e) (Nat.add ec99905_8209_1_953 ec99905_8209_1_1123) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1614 e ec_h0 (ec99905_8209_1_1630 e)

private theorem ec99905_8209_1_1695 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (ec99905_8209_1_489 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_739) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_739 (ec99905_8209_1_489 e) (ec99905_8209_1_1525 e) (ec99905_8209_1_1673 e)

private theorem ec99905_8209_1_1696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_739 (ec99905_8209_1_1525 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_739 (ec99905_8209_1_489 e) (ec99905_8209_1_1525 e) (ec99905_8209_1_1673 e)

private theorem ec99905_8209_1_1697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_489 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_739) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_739 (ec99905_8209_1_489 e) (ec99905_8209_1_1525 e) (ec99905_8209_1_1673 e)

private theorem ec99905_8209_1_1698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1363 e) (Nat.add ec99905_8209_1_1134 ec99905_8209_1_1125) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1616 e (ec99905_8209_1_1628 e)

private theorem ec99905_8209_1_1699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) ec99905_8209_1_1073 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_1091 ec99905_8209_1_1073) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1424 e ec99905_8209_1_1091 ec99905_8209_1_1073 Bool.true Bool.false (ec99905_8209_1_1689 e)

private theorem ec99905_8209_1_1700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) ec99905_8209_1_1151 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_1166 ec99905_8209_1_1151) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1424 e ec99905_8209_1_1166 ec99905_8209_1_1151 Bool.false Bool.true (ec99905_8209_1_1688 e)

private theorem ec99905_8209_1_1701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1363 e) ec99905_8209_1_1348 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1363 e) (Nat.add ec99905_8209_1_1275 ec99905_8209_1_1348) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1371 e ec99905_8209_1_1275 ec99905_8209_1_1348 Bool.true Bool.false (ec99905_8209_1_1694 e ec_h0)

private theorem ec99905_8209_1_1702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) ec99905_8209_1_46 ec99905_8209_1_917 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8209_1_88 ec99905_8209_1_46) (Nat.add ec99905_8209_1_1105 ec99905_8209_1_917) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1571 e ec99905_8209_1_88 ec99905_8209_1_46 ec99905_8209_1_1105 ec99905_8209_1_917 (ec99905_8209_1_1682 e)

private theorem ec99905_8209_1_1703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ (nat_lit 471859199)) ec99905_8209_1_1338) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1570 e ec99905_8209_1_1338 Bool.false (nat_lit 471859199) (ec99905_8209_1_1687 e)

private theorem ec99905_8209_1_1704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (ec99905_8209_1_604 e) ec99905_8209_1_982 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_1157 e) (ec99905_8209_1_604 e)) (Nat.add ec99905_8209_1_972 ec99905_8209_1_982) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1543 e (ec99905_8209_1_1157 e) (ec99905_8209_1_604 e) ec99905_8209_1_972 ec99905_8209_1_982 (ec99905_8209_1_1691 e)

private theorem ec99905_8209_1_1705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1185 e) (Nat.add ec99905_8209_1_655 ec99905_8209_1_555) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8209_1_1185 e) ec99905_8209_1_655 ec99905_8209_1_555 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_8209_1_1185 e) (ec99905_8209_1_885 e) (ec99905_8209_1_850 e) ec99905_8209_1_181 ec99905_8209_1_561 (ec99905_8209_1_1189 e (nat_lit 1) (ec99905_8209_1_885 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_8209_1_1469 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_8209_1_1185 e) (ec99905_8209_1_678 e) ec99905_8209_1_411 ec99905_8209_1_331 ec99905_8209_1_272 (ec99905_8209_1_1432 e) (ec99905_8209_1_1187 e ec99905_8209_1_31 ec99905_8209_1_411 (ec99905_8209_1_918 e) (ec99905_8209_1_1434 e))) (ec99905_8209_1_851 e)) (ec99905_8209_1_1685 e ec_h0)

private theorem ec99905_8209_1_1706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (ec99905_8209_1_1147 e) ec99905_8209_1_1257 → @Eq Real (ec99905_8209_1_1157 e) (ec99905_8209_1_1147 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_977 ec99905_8209_1_1257) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1544 e (ec99905_8209_1_1157 e) (ec99905_8209_1_1147 e) ec99905_8209_1_977 ec99905_8209_1_1257 (ec99905_8209_1_1692 e)

private theorem ec99905_8209_1_1707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_683 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 ec99905_8209_1_643) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1533 e ec99905_8209_1_643 (ec99905_8209_1_683 e) (ec99905_8209_1_1493 e) (ec99905_8209_1_1693 e)

private theorem ec99905_8209_1_1708 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_643 (ec99905_8209_1_1493 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_643 (ec99905_8209_1_683 e) (ec99905_8209_1_1493 e) (ec99905_8209_1_1693 e)

private theorem ec99905_8209_1_1709 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (ec99905_8209_1_683 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 ec99905_8209_1_643) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e ec99905_8209_1_643 (ec99905_8209_1_683 e) (ec99905_8209_1_1493 e) (ec99905_8209_1_1693 e)

private theorem ec99905_8209_1_1710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_919 ec99905_8209_1_845) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1424 e ec99905_8209_1_919 ec99905_8209_1_845 Bool.false Bool.true (ec99905_8209_1_1423 e ec99905_8209_1_907 Bool.false (nat_lit 65535) (ec99905_8209_1_1422 e (ec99905_8209_1_566 e) (ec99905_8209_1_673 e) ec99905_8209_1_658 ec99905_8209_1_638 (ec99905_8209_1_1427 e (ec99905_8209_1_495 e) ec99905_8209_1_646 (nat_lit 2) (ec99905_8209_1_1417 e ec99905_8209_1_354 (ec99905_8209_1_495 e) (ec99905_8209_1_1402 e) (ec99905_8209_1_1416 e))) (ec99905_8209_1_1415 e ec99905_8209_1_307 (ec99905_8209_1_673 e) (ec99905_8209_1_1393 e) (ec99905_8209_1_1501 e)) (ec99905_8209_1_1076 e))) (ec99905_8209_1_1680 e ec_h0)

private theorem ec99905_8209_1_1711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec99905_8209_1_885 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_8209_1_678 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e) (Nat.add ec99905_8209_1_655 ec99905_8209_1_555) (ec99905_8209_1_885 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_8209_1_678 e)) (ec99905_8209_1_172 (nat_lit 1)) (Nat.mul (nat_lit 2) ec99905_8209_1_327) (ec99905_8209_1_1187 e (nat_lit 1) (ec99905_8209_1_885 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_8209_1_1469 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8209_1_1185 e) (ec99905_8209_1_678 e) ec99905_8209_1_327 (nat_lit 2) (ec99905_8209_1_1189 e ec99905_8209_1_71 (ec99905_8209_1_678 e) (ec99905_8209_1_1036 e) (ec99905_8209_1_1193 e))) (nat_lit 0) ((by decide +kernel)) Bool.false (ec99905_8209_1_1705 e ec_h0)

private theorem ec99905_8209_1_1712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_152 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_733) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_733 (ec99905_8209_1_152 e) (ec99905_8209_1_1524 e) (ec99905_8209_1_1696 e)

private theorem ec99905_8209_1_1713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_733 (ec99905_8209_1_1524 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_733 (ec99905_8209_1_152 e) (ec99905_8209_1_1524 e) (ec99905_8209_1_1696 e)

private theorem ec99905_8209_1_1714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (ec99905_8209_1_152 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_733) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_733 (ec99905_8209_1_152 e) (ec99905_8209_1_1524 e) (ec99905_8209_1_1696 e)

private theorem ec99905_8209_1_1715 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_683 e))) ec99905_8209_1_968 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec99905_8209_1_1532 e) (ec99905_8209_1_683 e) ec99905_8209_1_968 (ec99905_8209_1_1709 e)

private theorem ec99905_8209_1_1716 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec99905_8209_1_683 e))) (Nat.mul (nat_lit 8) ec99905_8209_1_964) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1537 e (ec99905_8209_1_683 e) ec99905_8209_1_964 (nat_lit 8) (ec99905_8209_1_1707 e)

private theorem ec99905_8209_1_1717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_694 e) (ec99905_8209_1_673 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1103 ec99905_8209_1_1109) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1668 e (ec99905_8209_1_1612 e)

private theorem ec99905_8209_1_1718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1103 ec99905_8209_1_1109) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1717 e (ec99905_8209_1_682 e)

private theorem ec99905_8209_1_1719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_634 (ec99905_8209_1_1490 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_634 (ec99905_8209_1_803 e) (ec99905_8209_1_1490 e) (ec99905_8209_1_1708 e)

private theorem ec99905_8209_1_1720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_803 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 ec99905_8209_1_634) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1533 e ec99905_8209_1_634 (ec99905_8209_1_803 e) (ec99905_8209_1_1490 e) (ec99905_8209_1_1708 e)

private theorem ec99905_8209_1_1721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (ec99905_8209_1_803 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 ec99905_8209_1_634) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e ec99905_8209_1_634 (ec99905_8209_1_803 e) (ec99905_8209_1_1490 e) (ec99905_8209_1_1708 e)

private theorem ec99905_8209_1_1722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_8209_1_152 e))) (Nat.mul (nat_lit 3) ec99905_8209_1_1082) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1568 e (ec99905_8209_1_152 e) ec99905_8209_1_1082 (nat_lit 3) (ec99905_8209_1_1712 e)

private theorem ec99905_8209_1_1723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1292 e) (Nat.add ec99905_8209_1_1122 ec99905_8209_1_1326) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1642 e ec_h0 (ec99905_8209_1_1662 e)

private theorem ec99905_8209_1_1724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (ec99905_8209_1_489 e) ec99905_8209_1_862 → @LT.lt Real Real.instLT (ec99905_8209_1_704 e) (ec99905_8209_1_489 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_976 ec99905_8209_1_862) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1536 e (ec99905_8209_1_704 e) (ec99905_8209_1_489 e) ec99905_8209_1_976 ec99905_8209_1_862 (ec99905_8209_1_1716 e)

private theorem ec99905_8209_1_1725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (ec99905_8209_1_716 e) ec99905_8209_1_888 → @Eq Real (ec99905_8209_1_716 e) (ec99905_8209_1_701 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_968 ec99905_8209_1_888) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1538 e (ec99905_8209_1_701 e) (ec99905_8209_1_716 e) ec99905_8209_1_968 ec99905_8209_1_888 (ec99905_8209_1_1715 e)

private theorem ec99905_8209_1_1726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ (nat_lit 471859199)) ec99905_8209_1_1331) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1570 e ec99905_8209_1_1331 Bool.false (nat_lit 471859199) (ec99905_8209_1_1718 e)

private theorem ec99905_8209_1_1727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (ec99905_8209_1_762 e) ec99905_8209_1_1002 → @Eq Real (ec99905_8209_1_803 e) (ec99905_8209_1_762 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_955 ec99905_8209_1_1002) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1544 e (ec99905_8209_1_803 e) (ec99905_8209_1_762 e) ec99905_8209_1_955 ec99905_8209_1_1002 (ec99905_8209_1_1720 e)

private theorem ec99905_8209_1_1728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (ec99905_8209_1_575 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_713) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_713 (ec99905_8209_1_575 e) (ec99905_8209_1_1519 e) (ec99905_8209_1_1713 e)

private theorem ec99905_8209_1_1729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_713 (ec99905_8209_1_1519 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_713 (ec99905_8209_1_575 e) (ec99905_8209_1_1519 e) (ec99905_8209_1_1713 e)

private theorem ec99905_8209_1_1730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_575 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_713) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_713 (ec99905_8209_1_575 e) (ec99905_8209_1_1519 e) (ec99905_8209_1_1713 e)

private theorem ec99905_8209_1_1731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec99905_8209_1_495 e))) (Nat.mul (nat_lit 16) ec99905_8209_1_1119) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (Nat.add (Nat.add ec99905_8209_1_1584 ec99905_8209_1_1589) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 16) ec99905_8209_1_1119) ec99905_8209_1_1094)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (Nat.add ec99905_8209_1_1584 ec99905_8209_1_1589) s → @LE.le Real Real.instLE (ec99905_8209_1_489 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec99905_8209_1_495 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) (Nat.add ec99905_8209_1_1584 ec99905_8209_1_1589) (ec99905_8209_1_489 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec99905_8209_1_495 e)) ec99905_8209_1_1094 (Nat.mul (nat_lit 16) ec99905_8209_1_1119) (ec99905_8209_1_1695 e)

private theorem ec99905_8209_1_1732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (ec99905_8209_1_1229 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 ec99905_8209_1_606) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e ec99905_8209_1_606 (ec99905_8209_1_1229 e) (ec99905_8209_1_1476 e) (ec99905_8209_1_1719 e)

private theorem ec99905_8209_1_1733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_606 (ec99905_8209_1_1476 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_606 (ec99905_8209_1_1229 e) (ec99905_8209_1_1476 e) (ec99905_8209_1_1719 e)

private theorem ec99905_8209_1_1734 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_1229 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 ec99905_8209_1_606) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1533 e ec99905_8209_1_606 (ec99905_8209_1_1229 e) (ec99905_8209_1_1476 e) (ec99905_8209_1_1719 e)

private theorem ec99905_8209_1_1735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (ec99905_8209_1_546 e) ec99905_8209_1_1041 → @Eq Real (ec99905_8209_1_546 e) (ec99905_8209_1_241 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1093 ec99905_8209_1_1041) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1569 e (ec99905_8209_1_241 e) (ec99905_8209_1_546 e) ec99905_8209_1_1093 ec99905_8209_1_1041 (ec99905_8209_1_1722 e)

private theorem ec99905_8209_1_1736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_762 e) (ec99905_8209_1_534 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_997 ec99905_8209_1_1024) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1670 e (ec99905_8209_1_1646 e)

private theorem ec99905_8209_1_1737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_997 ec99905_8209_1_1024) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1736 e (ec99905_8209_1_1140 e)

private theorem ec99905_8209_1_1738 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (ec99905_8209_1_523 e) ec99905_8209_1_1095 → @Eq Real (ec99905_8209_1_575 e) (ec99905_8209_1_523 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1074 ec99905_8209_1_1095) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1575 e (ec99905_8209_1_575 e) (ec99905_8209_1_523 e) ec99905_8209_1_1074 ec99905_8209_1_1095 (ec99905_8209_1_1730 e)

private theorem ec99905_8209_1_1739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (ec99905_8209_1_803 e) ec99905_8209_1_958 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_1229 e) (ec99905_8209_1_803 e)) (Nat.add ec99905_8209_1_948 ec99905_8209_1_958) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1543 e (ec99905_8209_1_1229 e) (ec99905_8209_1_803 e) ec99905_8209_1_948 ec99905_8209_1_958 (ec99905_8209_1_1732 e)

private theorem ec99905_8209_1_1740 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (ec99905_8209_1_1215 e) ec99905_8209_1_1234 → @Eq Real (ec99905_8209_1_1229 e) (ec99905_8209_1_1215 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_949 ec99905_8209_1_1234) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1544 e (ec99905_8209_1_1229 e) (ec99905_8209_1_1215 e) ec99905_8209_1_949 ec99905_8209_1_1234 (ec99905_8209_1_1734 e)

private theorem ec99905_8209_1_1741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_495 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 ec99905_8209_1_577) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1533 e ec99905_8209_1_577 (ec99905_8209_1_495 e) (ec99905_8209_1_1474 e) (ec99905_8209_1_1733 e)

private theorem ec99905_8209_1_1742 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_577 (ec99905_8209_1_1474 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_577 (ec99905_8209_1_495 e) (ec99905_8209_1_1474 e) (ec99905_8209_1_1733 e)

private theorem ec99905_8209_1_1743 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (ec99905_8209_1_495 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 ec99905_8209_1_577) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e ec99905_8209_1_577 (ec99905_8209_1_495 e) (ec99905_8209_1_1474 e) (ec99905_8209_1_1733 e)

private theorem ec99905_8209_1_1744 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_8209_1_885 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec99905_8209_1_678 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_85 (nat_lit 1) (ec99905_8209_1_885 e) (ec99905_8209_1_678 e) (ec99905_8209_1_1604 e) (ec99905_8209_1_1711 e ec_h0)

private theorem ec99905_8209_1_1745 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (ec99905_8209_1_650 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_700) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_700 (ec99905_8209_1_650 e) (ec99905_8209_1_1514 e) (ec99905_8209_1_1729 e)

private theorem ec99905_8209_1_1746 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_700 (ec99905_8209_1_1514 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_700 (ec99905_8209_1_650 e) (ec99905_8209_1_1514 e) (ec99905_8209_1_1729 e)

private theorem ec99905_8209_1_1747 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_650 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_700) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_700 (ec99905_8209_1_650 e) (ec99905_8209_1_1514 e) (ec99905_8209_1_1729 e)

private theorem ec99905_8209_1_1748 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.mul (Nat.succ (nat_lit 39)) ec99905_8209_1_1248) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1539 e ec99905_8209_1_1248 Bool.false (nat_lit 39) (ec99905_8209_1_1737 e)

private theorem ec99905_8209_1_1749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_8209_1_765 e) (ec99905_8209_1_556 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 485000) ec99905_8209_1_360 (ec99905_8209_1_1270 e) (Nat.add ec99905_8209_1_1122 ec99905_8209_1_1326) (ec99905_8209_1_765 e) (ec99905_8209_1_556 e) (Nat.add ec99905_8209_1_613 ec99905_8209_1_516) (ec99905_8209_1_369 ec99905_8209_1_119) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_8209_1_1292 e) (ec99905_8209_1_546 e) ec99905_8209_1_513 ec99905_8209_1_613 ec99905_8209_1_516 (ec99905_8209_1_1294 e ec99905_8209_1_314 (ec99905_8209_1_546 e) (ec99905_8209_1_1199 e) (ec99905_8209_1_1298 e)) (ec99905_8209_1_1311 e ec99905_8209_1_446 ec99905_8209_1_476 (nat_lit 4) (ec99905_8209_1_1294 e ec99905_8209_1_67 ec99905_8209_1_446 (ec99905_8209_1_528 e) (ec99905_8209_1_1521 e)))) (ec99905_8209_1_1290 e ec99905_8209_1_119 (ec99905_8209_1_556 e) (ec99905_8209_1_799 e) (ec99905_8209_1_1504 e)) (nat_lit 24) ((by decide +kernel)) (ec99905_8209_1_1723 e ec_h0)

private theorem ec99905_8209_1_1750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ec99905_8209_1_520 e (ec99905_8209_1_537 e) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec99905_8209_1_520 e (ec99905_8209_1_537 e)) (ec99905_8209_1_556 e) (ec99905_8209_1_765 e) (ec99905_8209_1_605 e (ec99905_8209_1_480 e) (ec99905_8209_1_910 e ec_h0)) (ec99905_8209_1_1749 e ec_h0)

private theorem ec99905_8209_1_1751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_8209_1_537 e) (ec99905_8209_1_489 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_525 e (ec99905_8209_1_537 e) (ec99905_8209_1_1750 e ec_h0)

private theorem ec99905_8209_1_1752 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_8209_1_495 e)) (Nat.mul (nat_lit 2) ec99905_8209_1_940) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1542 e (ec99905_8209_1_495 e) ec99905_8209_1_940 (nat_lit 2) (ec99905_8209_1_1743 e)

private theorem ec99905_8209_1_1753 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec99905_8209_1_495 e))) (Nat.mul (nat_lit 8) ec99905_8209_1_942) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1537 e (ec99905_8209_1_495 e) ec99905_8209_1_942 (nat_lit 8) (ec99905_8209_1_1741 e)

private theorem ec99905_8209_1_1754 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_562 (ec99905_8209_1_1448 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_562 (ec99905_8209_1_1333 e) (ec99905_8209_1_1448 e) (ec99905_8209_1_1742 e)

private theorem ec99905_8209_1_1755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (ec99905_8209_1_1333 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 ec99905_8209_1_562) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e ec99905_8209_1_562 (ec99905_8209_1_1333 e) (ec99905_8209_1_1448 e) (ec99905_8209_1_1742 e)

private theorem ec99905_8209_1_1756 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_1333 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 ec99905_8209_1_562) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1533 e ec99905_8209_1_562 (ec99905_8209_1_1333 e) (ec99905_8209_1_1448 e) (ec99905_8209_1_1742 e)

private theorem ec99905_8209_1_1757 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_552 e) ec99905_8209_1_506) ec99905_8209_1_1144 → @LT.lt Real Real.instLT (ec99905_8209_1_650 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_552 e) ec99905_8209_1_506) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1071 ec99905_8209_1_1144) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1572 e (ec99905_8209_1_650 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_552 e) ec99905_8209_1_506) ec99905_8209_1_1071 ec99905_8209_1_1144 (ec99905_8209_1_1747 e)

private theorem ec99905_8209_1_1758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_680 (ec99905_8209_1_1508 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_680 (ec99905_8209_1_1033 e) (ec99905_8209_1_1508 e) (ec99905_8209_1_1746 e)

private theorem ec99905_8209_1_1759 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (ec99905_8209_1_1033 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_680) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_680 (ec99905_8209_1_1033 e) (ec99905_8209_1_1508 e) (ec99905_8209_1_1746 e)

private theorem ec99905_8209_1_1760 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_1033 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_680) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_680 (ec99905_8209_1_1033 e) (ec99905_8209_1_1508 e) (ec99905_8209_1_1746 e)

private theorem ec99905_8209_1_1761 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_511 (ec99905_8209_1_1430 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_511 (ec99905_8209_1_673 e) (ec99905_8209_1_1430 e) (ec99905_8209_1_1754 e)

private theorem ec99905_8209_1_1762 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_673 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 ec99905_8209_1_511) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1533 e ec99905_8209_1_511 (ec99905_8209_1_673 e) (ec99905_8209_1_1430 e) (ec99905_8209_1_1754 e)

private theorem ec99905_8209_1_1763 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (ec99905_8209_1_673 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 ec99905_8209_1_511) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e ec99905_8209_1_511 (ec99905_8209_1_673 e) (ec99905_8209_1_1430 e) (ec99905_8209_1_1754 e)

private theorem ec99905_8209_1_1764 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (ec99905_8209_1_1329 e) ec99905_8209_1_1208 → @Eq Real (ec99905_8209_1_1333 e) (ec99905_8209_1_1329 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_936 ec99905_8209_1_1208) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1544 e (ec99905_8209_1_1333 e) (ec99905_8209_1_1329 e) ec99905_8209_1_936 ec99905_8209_1_1208 (ec99905_8209_1_1756 e)

private theorem ec99905_8209_1_1765 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (Nat.add (Nat.add ec99905_8209_1_1584 ec99905_8209_1_1589) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 16) ec99905_8209_1_1119) ec99905_8209_1_1094)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (Nat.add ec99905_8209_1_1584 ec99905_8209_1_1589) s → @LE.le Real Real.instLE (ec99905_8209_1_489 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec99905_8209_1_495 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1731 e (ec99905_8209_1_1568 e (ec99905_8209_1_495 e) ec99905_8209_1_1119 (nat_lit 16) (ec99905_8209_1_1563 e ec99905_8209_1_819 (ec99905_8209_1_495 e) (ec99905_8209_1_1552 e) (ec99905_8209_1_1565 e)))

private theorem ec99905_8209_1_1766 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (Nat.add (Nat.add ec99905_8209_1_1584 ec99905_8209_1_1589) (Nat.mul (Nat.succ (nat_lit 58982399)) (Nat.add (Nat.mul (nat_lit 16) ec99905_8209_1_1119) ec99905_8209_1_1094)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (Nat.add ec99905_8209_1_1584 ec99905_8209_1_1589) s → @LE.le Real Real.instLE (ec99905_8209_1_489 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec99905_8209_1_495 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1765 e (nat_lit 58982399)

private theorem ec99905_8209_1_1767 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (Nat.add ec99905_8209_1_1584 ec99905_8209_1_1589) s → @LE.le Real Real.instLE (ec99905_8209_1_489 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec99905_8209_1_495 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1766 e ((by decide +kernel))

private theorem ec99905_8209_1_1768 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (Nat.add ec99905_8209_1_1584 ec99905_8209_1_1589) Bool.true → @LE.le Real Real.instLE (ec99905_8209_1_489 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec99905_8209_1_495 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1767 e Bool.true

private theorem ec99905_8209_1_1769 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8209_1_72) ec99905_8209_1_973 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_1033 e) ec99905_8209_1_72)) (Nat.add ec99905_8209_1_1045 ec99905_8209_1_973) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_8209_1_1567 e) (ec99905_8209_1_1033 e) ec99905_8209_1_72 ec99905_8209_1_1045 ec99905_8209_1_973 (ec99905_8209_1_1760 e)

private theorem ec99905_8209_1_1770 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (ec99905_8209_1_650 e) ec99905_8209_1_1072 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_1033 e) (ec99905_8209_1_650 e)) (Nat.add ec99905_8209_1_1054 ec99905_8209_1_1072) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1571 e (ec99905_8209_1_1033 e) (ec99905_8209_1_650 e) ec99905_8209_1_1054 ec99905_8209_1_1072 (ec99905_8209_1_1759 e)

private theorem ec99905_8209_1_1771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (ec99905_8209_1_566 e) ec99905_8209_1_950 → @Eq Real (ec99905_8209_1_673 e) (ec99905_8209_1_566 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_927 ec99905_8209_1_950) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1544 e (ec99905_8209_1_673 e) (ec99905_8209_1_566 e) ec99905_8209_1_927 ec99905_8209_1_950 (ec99905_8209_1_1762 e)

private theorem ec99905_8209_1_1772 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_472 (ec99905_8209_1_1405 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_472 (ec99905_8209_1_694 e) (ec99905_8209_1_1405 e) (ec99905_8209_1_1761 e)

private theorem ec99905_8209_1_1773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (ec99905_8209_1_694 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 ec99905_8209_1_472) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e ec99905_8209_1_472 (ec99905_8209_1_694 e) (ec99905_8209_1_1405 e) (ec99905_8209_1_1761 e)

private theorem ec99905_8209_1_1774 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_694 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 ec99905_8209_1_472) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1533 e ec99905_8209_1_472 (ec99905_8209_1_694 e) (ec99905_8209_1_1405 e) (ec99905_8209_1_1761 e)

private theorem ec99905_8209_1_1775 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_1157 e) (ec99905_8209_1_1147 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_977 ec99905_8209_1_1257) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1706 e (ec99905_8209_1_1666 e)

private theorem ec99905_8209_1_1776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (ec99905_8209_1_546 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_667) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_667 (ec99905_8209_1_546 e) (ec99905_8209_1_1503 e) (ec99905_8209_1_1758 e)

private theorem ec99905_8209_1_1777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_667 (ec99905_8209_1_1503 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_667 (ec99905_8209_1_546 e) (ec99905_8209_1_1503 e) (ec99905_8209_1_1758 e)

private theorem ec99905_8209_1_1778 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_546 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_667) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_667 (ec99905_8209_1_546 e) (ec99905_8209_1_1503 e) (ec99905_8209_1_1758 e)

private theorem ec99905_8209_1_1779 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) ec99905_8209_1_506 ec99905_8209_1_837 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_694 e) ec99905_8209_1_506) (Nat.add ec99905_8209_1_912 ec99905_8209_1_837) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1543 e (ec99905_8209_1_694 e) ec99905_8209_1_506 ec99905_8209_1_912 ec99905_8209_1_837 (ec99905_8209_1_1773 e)

private theorem ec99905_8209_1_1780 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (ec99905_8209_1_673 e) ec99905_8209_1_926 → @Eq Real (ec99905_8209_1_694 e) (ec99905_8209_1_673 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_915 ec99905_8209_1_926) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1544 e (ec99905_8209_1_694 e) (ec99905_8209_1_673 e) ec99905_8209_1_915 ec99905_8209_1_926 (ec99905_8209_1_1774 e)

private theorem ec99905_8209_1_1781 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_437 (ec99905_8209_1_1398 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_437 ec99905_8209_1_50 (ec99905_8209_1_1398 e) (ec99905_8209_1_1772 e)

private theorem ec99905_8209_1_1782 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) ec99905_8209_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 ec99905_8209_1_437) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e ec99905_8209_1_437 ec99905_8209_1_50 (ec99905_8209_1_1398 e) (ec99905_8209_1_1772 e)

private theorem ec99905_8209_1_1783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8209_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 ec99905_8209_1_437) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1533 e ec99905_8209_1_437 ec99905_8209_1_50 (ec99905_8209_1_1398 e) (ec99905_8209_1_1772 e)

private theorem ec99905_8209_1_1784 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_1157 e) (ec99905_8209_1_604 e)) (Nat.add ec99905_8209_1_972 ec99905_8209_1_982) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1704 e (ec99905_8209_1_1677 e)

private theorem ec99905_8209_1_1785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12) (ec99905_8209_1_546 e))) (Nat.mul (nat_lit 12) ec99905_8209_1_1043) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1568 e (ec99905_8209_1_546 e) ec99905_8209_1_1043 (nat_lit 12) (ec99905_8209_1_1778 e)

private theorem ec99905_8209_1_1786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_652 (ec99905_8209_1_1500 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_652 (ec99905_8209_1_480 e) (ec99905_8209_1_1500 e) (ec99905_8209_1_1777 e)

private theorem ec99905_8209_1_1787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_480 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_652) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_652 (ec99905_8209_1_480 e) (ec99905_8209_1_1500 e) (ec99905_8209_1_1777 e)

private theorem ec99905_8209_1_1788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (ec99905_8209_1_480 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_652) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_652 (ec99905_8209_1_480 e) (ec99905_8209_1_1500 e) (ec99905_8209_1_1777 e)

private theorem ec99905_8209_1_1789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_1091 ec99905_8209_1_1073) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1699 e (ec99905_8209_1_1690 e)

private theorem ec99905_8209_1_1790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_8209_1_50) (Nat.mul (nat_lit 2) ec99905_8209_1_908) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1542 e ec99905_8209_1_50 ec99905_8209_1_908 (nat_lit 2) (ec99905_8209_1_1782 e)

private theorem ec99905_8209_1_1791 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) ec99905_8209_1_446 ec99905_8209_1_820 → @Eq Real ec99905_8209_1_50 ec99905_8209_1_446 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_900 ec99905_8209_1_820) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1544 e ec99905_8209_1_50 ec99905_8209_1_446 ec99905_8209_1_900 ec99905_8209_1_820 (ec99905_8209_1_1783 e)

private theorem ec99905_8209_1_1792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_399 (ec99905_8209_1_1382 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_399 (ec99905_8209_1_716 e) (ec99905_8209_1_1382 e) (ec99905_8209_1_1781 e)

private theorem ec99905_8209_1_1793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (ec99905_8209_1_716 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 ec99905_8209_1_399) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e ec99905_8209_1_399 (ec99905_8209_1_716 e) (ec99905_8209_1_1382 e) (ec99905_8209_1_1781 e)

private theorem ec99905_8209_1_1794 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_716 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 ec99905_8209_1_399) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1533 e ec99905_8209_1_399 (ec99905_8209_1_716 e) (ec99905_8209_1_1382 e) (ec99905_8209_1_1781 e)

private theorem ec99905_8209_1_1795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1363 e) (Nat.add ec99905_8209_1_1275 ec99905_8209_1_1348) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1701 e ec_h0 (ec99905_8209_1_1698 e)

private theorem ec99905_8209_1_1796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) ec99905_8209_1_1366 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_1284 ec99905_8209_1_1366) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1424 e ec99905_8209_1_1284 ec99905_8209_1_1366 Bool.true Bool.true (ec99905_8209_1_1789 e)

private theorem ec99905_8209_1_1797 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (ec99905_8209_1_703 e) ec99905_8209_1_985 → @Eq Real (ec99905_8209_1_703 e) (ec99905_8209_1_589 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1051 ec99905_8209_1_985) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1569 e (ec99905_8209_1_589 e) (ec99905_8209_1_703 e) ec99905_8209_1_1051 ec99905_8209_1_985 (ec99905_8209_1_1785 e)

private theorem ec99905_8209_1_1798 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_803 e) (ec99905_8209_1_762 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_955 ec99905_8209_1_1002) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1727 e (ec99905_8209_1_1659 e)

private theorem ec99905_8209_1_1799 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_955 ec99905_8209_1_1002) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1798 e (ec99905_8209_1_778 e)

private theorem ec99905_8209_1_1800 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_8209_1_480 e)) (Nat.mul (nat_lit 2) ec99905_8209_1_1032) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1574 e (ec99905_8209_1_480 e) ec99905_8209_1_1032 (nat_lit 2) (ec99905_8209_1_1788 e)

private theorem ec99905_8209_1_1801 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec99905_8209_1_480 e))) (Nat.mul (nat_lit 16) ec99905_8209_1_1035) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1568 e (ec99905_8209_1_480 e) ec99905_8209_1_1035 (nat_lit 16) (ec99905_8209_1_1787 e)

private theorem ec99905_8209_1_1802 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (ec99905_8209_1_737 e) ec99905_8209_1_869 → @Eq Real (ec99905_8209_1_737 e) (ec99905_8209_1_716 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_884 ec99905_8209_1_869) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1538 e (ec99905_8209_1_716 e) (ec99905_8209_1_737 e) ec99905_8209_1_884 ec99905_8209_1_869 (ec99905_8209_1_1794 e)

private theorem ec99905_8209_1_1803 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_737 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 ec99905_8209_1_355) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1533 e ec99905_8209_1_355 (ec99905_8209_1_737 e) (ec99905_8209_1_1330 e) (ec99905_8209_1_1792 e)

private theorem ec99905_8209_1_1804 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_355 (ec99905_8209_1_1330 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_355 (ec99905_8209_1_737 e) (ec99905_8209_1_1330 e) (ec99905_8209_1_1792 e)

private theorem ec99905_8209_1_1805 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (ec99905_8209_1_737 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 ec99905_8209_1_355) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e ec99905_8209_1_355 (ec99905_8209_1_737 e) (ec99905_8209_1_1330 e) (ec99905_8209_1_1792 e)

private theorem ec99905_8209_1_1806 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_647 (ec99905_8209_1_1497 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_647 (ec99905_8209_1_762 e) (ec99905_8209_1_1497 e) (ec99905_8209_1_1786 e)

private theorem ec99905_8209_1_1807 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_762 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_647) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_647 (ec99905_8209_1_762 e) (ec99905_8209_1_1497 e) (ec99905_8209_1_1786 e)

private theorem ec99905_8209_1_1808 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (ec99905_8209_1_762 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_647) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_647 (ec99905_8209_1_762 e) (ec99905_8209_1_1497 e) (ec99905_8209_1_1786 e)

private theorem ec99905_8209_1_1809 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.mul (Nat.succ (nat_lit 39)) ec99905_8209_1_1232) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1539 e ec99905_8209_1_1232 Bool.false (nat_lit 39) (ec99905_8209_1_1799 e)

private theorem ec99905_8209_1_1810 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_1166 ec99905_8209_1_1151) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1700 e (ec99905_8209_1_1710 e ec_h0)

private theorem ec99905_8209_1_1811 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (ec99905_8209_1_489 e) ec99905_8209_1_1094 → @LT.lt Real Real.instLT (ec99905_8209_1_537 e) (ec99905_8209_1_489 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1042 ec99905_8209_1_1094) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1572 e (ec99905_8209_1_537 e) (ec99905_8209_1_489 e) ec99905_8209_1_1042 ec99905_8209_1_1094 (ec99905_8209_1_1801 e)

private theorem ec99905_8209_1_1812 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_489 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 ec99905_8209_1_339) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1533 e ec99905_8209_1_339 (ec99905_8209_1_489 e) (ec99905_8209_1_1251 e) (ec99905_8209_1_1804 e)

private theorem ec99905_8209_1_1813 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_339 (ec99905_8209_1_1251 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_339 (ec99905_8209_1_489 e) (ec99905_8209_1_1251 e) (ec99905_8209_1_1804 e)

private theorem ec99905_8209_1_1814 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (ec99905_8209_1_489 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 ec99905_8209_1_339) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e ec99905_8209_1_339 (ec99905_8209_1_489 e) (ec99905_8209_1_1251 e) (ec99905_8209_1_1804 e)

private theorem ec99905_8209_1_1815 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (ec99905_8209_1_1333 e) ec99905_8209_1_935 → @LT.lt Real Real.instLT (ec99905_8209_1_737 e) (ec99905_8209_1_1333 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_871 ec99905_8209_1_935) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1536 e (ec99905_8209_1_737 e) (ec99905_8209_1_1333 e) ec99905_8209_1_871 ec99905_8209_1_935 (ec99905_8209_1_1803 e)

private theorem ec99905_8209_1_1816 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) ec99905_8209_1_1394 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1236 ec99905_8209_1_1394) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1540 e ec99905_8209_1_1236 ec99905_8209_1_1394 Bool.false Bool.false (ec99905_8209_1_1809 e)

private theorem ec99905_8209_1_1817 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (ec99905_8209_1_534 e) ec99905_8209_1_1040 → @Eq Real (ec99905_8209_1_762 e) (ec99905_8209_1_534 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1020 ec99905_8209_1_1040) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1575 e (ec99905_8209_1_762 e) (ec99905_8209_1_534 e) ec99905_8209_1_1020 ec99905_8209_1_1040 (ec99905_8209_1_1807 e)

private theorem ec99905_8209_1_1818 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_604 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_631) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_631 (ec99905_8209_1_604 e) (ec99905_8209_1_1492 e) (ec99905_8209_1_1806 e)

private theorem ec99905_8209_1_1819 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_631 (ec99905_8209_1_1492 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_631 (ec99905_8209_1_604 e) (ec99905_8209_1_1492 e) (ec99905_8209_1_1806 e)

private theorem ec99905_8209_1_1820 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (ec99905_8209_1_604 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_631) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_631 (ec99905_8209_1_604 e) (ec99905_8209_1_1492 e) (ec99905_8209_1_1806 e)

private theorem ec99905_8209_1_1821 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_253 (ec99905_8209_1_1228 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_253 ec99905_8209_1_47 (ec99905_8209_1_1228 e) (ec99905_8209_1_1813 e)

private theorem ec99905_8209_1_1822 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8209_1_47) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 ec99905_8209_1_253) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1533 e ec99905_8209_1_253 ec99905_8209_1_47 (ec99905_8209_1_1228 e) (ec99905_8209_1_1813 e)

private theorem ec99905_8209_1_1823 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) ec99905_8209_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 ec99905_8209_1_253) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e ec99905_8209_1_253 ec99905_8209_1_47 (ec99905_8209_1_1228 e) (ec99905_8209_1_1813 e)

private theorem ec99905_8209_1_1824 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_8209_1_50) ec99905_8209_1_914 → @Eq Real ec99905_8209_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_8209_1_50) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_846 ec99905_8209_1_914) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1544 e ec99905_8209_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_8209_1_50) ec99905_8209_1_846 ec99905_8209_1_914 (ec99905_8209_1_1822 e)

private theorem ec99905_8209_1_1825 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (ec99905_8209_1_903 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 ec99905_8209_1_229) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e ec99905_8209_1_229 (ec99905_8209_1_903 e) (ec99905_8209_1_999 e) (ec99905_8209_1_1821 e)

private theorem ec99905_8209_1_1826 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_229 (ec99905_8209_1_999 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_229 (ec99905_8209_1_903 e) (ec99905_8209_1_999 e) (ec99905_8209_1_1821 e)

private theorem ec99905_8209_1_1827 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_903 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 ec99905_8209_1_229) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1533 e ec99905_8209_1_229 (ec99905_8209_1_903 e) (ec99905_8209_1_999 e) (ec99905_8209_1_1821 e)

private theorem ec99905_8209_1_1828 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (ec99905_8209_1_575 e) ec99905_8209_1_1075 → @Eq Real (ec99905_8209_1_604 e) (ec99905_8209_1_575 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1009 ec99905_8209_1_1075) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1575 e (ec99905_8209_1_604 e) (ec99905_8209_1_575 e) ec99905_8209_1_1009 ec99905_8209_1_1075 (ec99905_8209_1_1818 e)

private theorem ec99905_8209_1_1829 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_602 (ec99905_8209_1_1482 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_602 (ec99905_8209_1_1157 e) (ec99905_8209_1_1482 e) (ec99905_8209_1_1819 e)

private theorem ec99905_8209_1_1830 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (ec99905_8209_1_1157 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_602) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_602 (ec99905_8209_1_1157 e) (ec99905_8209_1_1482 e) (ec99905_8209_1_1819 e)

private theorem ec99905_8209_1_1831 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_1157 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_602) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_602 (ec99905_8209_1_1157 e) (ec99905_8209_1_1482 e) (ec99905_8209_1_1819 e)

private theorem ec99905_8209_1_1832 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_8209_1_895 e) (ec99905_8209_1_556 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 598000) ec99905_8209_1_385 (ec99905_8209_1_1353 e) (Nat.add ec99905_8209_1_1275 ec99905_8209_1_1348) (ec99905_8209_1_895 e) (ec99905_8209_1_556 e) (Nat.add ec99905_8209_1_568 ec99905_8209_1_542) (ec99905_8209_1_409 ec99905_8209_1_201) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_8209_1_1363 e) (ec99905_8209_1_703 e) ec99905_8209_1_487 ec99905_8209_1_568 ec99905_8209_1_542 (ec99905_8209_1_1369 e ec99905_8209_1_133 (ec99905_8209_1_703 e) (ec99905_8209_1_798 e) (ec99905_8209_1_1562 e)) (ec99905_8209_1_1372 e ec99905_8209_1_446 ec99905_8209_1_512 (nat_lit 3) (ec99905_8209_1_1369 e ec99905_8209_1_81 ec99905_8209_1_446 (ec99905_8209_1_522 e) (ec99905_8209_1_1585 e)))) (ec99905_8209_1_1368 e ec99905_8209_1_201 (ec99905_8209_1_556 e) (ec99905_8209_1_1087 e) (ec99905_8209_1_1527 e)) (nat_lit 99) ((by decide +kernel)) (ec99905_8209_1_1795 e ec_h0)

private theorem ec99905_8209_1_1833 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ec99905_8209_1_520 e (ec99905_8209_1_704 e) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec99905_8209_1_520 e (ec99905_8209_1_704 e)) (ec99905_8209_1_556 e) (ec99905_8209_1_895 e) (ec99905_8209_1_616 e (ec99905_8209_1_683 e) (ec99905_8209_1_910 e ec_h0)) (ec99905_8209_1_1832 e ec_h0)

private theorem ec99905_8209_1_1834 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_8209_1_704 e) (ec99905_8209_1_489 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_525 e (ec99905_8209_1_704 e) (ec99905_8209_1_1833 e ec_h0)

private theorem ec99905_8209_1_1835 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec99905_8209_1_495 e))) (Nat.mul (nat_lit 8) ec99905_8209_1_942) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 23611832414348226074400) ec99905_8209_1_738 (Nat.add (Nat.add ec99905_8209_1_1511 ec99905_8209_1_1581) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 8) ec99905_8209_1_942) ec99905_8209_1_862)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (Nat.add ec99905_8209_1_1511 ec99905_8209_1_1581) s → @LE.le Real Real.instLE (ec99905_8209_1_489 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec99905_8209_1_495 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) (Nat.add ec99905_8209_1_1511 ec99905_8209_1_1581) (ec99905_8209_1_489 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec99905_8209_1_495 e)) ec99905_8209_1_862 (Nat.mul (nat_lit 8) ec99905_8209_1_942) (ec99905_8209_1_1814 e)

private theorem ec99905_8209_1_1836 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_575 e) (ec99905_8209_1_523 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1074 ec99905_8209_1_1095) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1738 e (ec99905_8209_1_1697 e)

private theorem ec99905_8209_1_1837 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1074 ec99905_8209_1_1095) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1836 e (ec99905_8209_1_521 e)

private theorem ec99905_8209_1_1838 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8209_1_446) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 ec99905_8209_1_121) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1533 e ec99905_8209_1_121 ec99905_8209_1_446 (ec99905_8209_1_835 e) (ec99905_8209_1_1826 e)

private theorem ec99905_8209_1_1839 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_121 (ec99905_8209_1_835 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_121 ec99905_8209_1_446 (ec99905_8209_1_835 e) (ec99905_8209_1_1826 e)

private theorem ec99905_8209_1_1840 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) ec99905_8209_1_446 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 ec99905_8209_1_121) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e ec99905_8209_1_121 ec99905_8209_1_446 (ec99905_8209_1_835 e) (ec99905_8209_1_1826 e)

private theorem ec99905_8209_1_1841 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) ec99905_8209_1_47 ec99905_8209_1_848 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_903 e) ec99905_8209_1_47) (Nat.add ec99905_8209_1_831 ec99905_8209_1_848) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1543 e (ec99905_8209_1_903 e) ec99905_8209_1_47 ec99905_8209_1_831 ec99905_8209_1_848 (ec99905_8209_1_1825 e)

private theorem ec99905_8209_1_1842 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_694 e) ec99905_8209_1_506) ec99905_8209_1_1146 → @LE.le Real Real.instLE (ec99905_8209_1_903 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_694 e) ec99905_8209_1_506) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_834 ec99905_8209_1_1146) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1541 e (ec99905_8209_1_903 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_694 e) ec99905_8209_1_506) ec99905_8209_1_834 ec99905_8209_1_1146 (ec99905_8209_1_1827 e)

private theorem ec99905_8209_1_1843 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (ec99905_8209_1_604 e) ec99905_8209_1_1007 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_1157 e) (ec99905_8209_1_604 e)) (Nat.add ec99905_8209_1_1000 ec99905_8209_1_1007) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1571 e (ec99905_8209_1_1157 e) (ec99905_8209_1_604 e) ec99905_8209_1_1000 ec99905_8209_1_1007 (ec99905_8209_1_1830 e)

private theorem ec99905_8209_1_1844 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_53 (ec99905_8209_1_702 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_53 ec99905_8209_1_151 (ec99905_8209_1_702 e) (ec99905_8209_1_1839 e)

private theorem ec99905_8209_1_1845 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) ec99905_8209_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 ec99905_8209_1_53) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e ec99905_8209_1_53 ec99905_8209_1_151 (ec99905_8209_1_702 e) (ec99905_8209_1_1839 e)

private theorem ec99905_8209_1_1846 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8209_1_151) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 ec99905_8209_1_53) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1533 e ec99905_8209_1_53 ec99905_8209_1_151 (ec99905_8209_1_702 e) (ec99905_8209_1_1839 e)

private theorem ec99905_8209_1_1847 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_8209_1_446) (Nat.mul (nat_lit 2) ec99905_8209_1_820) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1550 e (nat_lit 2) (ec99905_8209_1_1840 e)

private theorem ec99905_8209_1_1848 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_8209_1_446)) (Nat.mul (nat_lit 100) ec99905_8209_1_818) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1537 e ec99905_8209_1_446 ec99905_8209_1_818 (nat_lit 100) (ec99905_8209_1_1838 e)

private theorem ec99905_8209_1_1849 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_8209_1_446) (Nat.mul (nat_lit 1) ec99905_8209_1_820) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1550 e (nat_lit 1) (ec99905_8209_1_1840 e)

private theorem ec99905_8209_1_1850 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (ec99905_8209_1_1147 e) ec99905_8209_1_1276 → @Eq Real (ec99905_8209_1_1157 e) (ec99905_8209_1_1147 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_998 ec99905_8209_1_1276) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1575 e (ec99905_8209_1_1157 e) (ec99905_8209_1_1147 e) ec99905_8209_1_998 ec99905_8209_1_1276 (ec99905_8209_1_1831 e)

private theorem ec99905_8209_1_1851 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_582 (ec99905_8209_1_1478 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_582 (ec99905_8209_1_703 e) (ec99905_8209_1_1478 e) (ec99905_8209_1_1829 e)

private theorem ec99905_8209_1_1852 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_703 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_582) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_582 (ec99905_8209_1_703 e) (ec99905_8209_1_1478 e) (ec99905_8209_1_1829 e)

private theorem ec99905_8209_1_1853 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (ec99905_8209_1_703 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_582) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_582 (ec99905_8209_1_703 e) (ec99905_8209_1_1478 e) (ec99905_8209_1_1829 e)

private theorem ec99905_8209_1_1854 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ (nat_lit 471859199)) ec99905_8209_1_1286) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1570 e ec99905_8209_1_1286 Bool.false (nat_lit 471859199) (ec99905_8209_1_1837 e)

private theorem ec99905_8209_1_1855 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (ec99905_8209_1_575 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 ec99905_8209_1_43) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e ec99905_8209_1_43 (ec99905_8209_1_575 e) ec99905_8209_1_296 (ec99905_8209_1_1844 e)

private theorem ec99905_8209_1_1856 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_43 ec99905_8209_1_296 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_43 (ec99905_8209_1_575 e) ec99905_8209_1_296 (ec99905_8209_1_1844 e)

private theorem ec99905_8209_1_1857 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_575 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 ec99905_8209_1_43) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1533 e ec99905_8209_1_43 (ec99905_8209_1_575 e) ec99905_8209_1_296 (ec99905_8209_1_1844 e)

private theorem ec99905_8209_1_1858 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (nat_lit 0) → @Eq Real ec99905_8209_1_151 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_805 (nat_lit 0)) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1544 e ec99905_8209_1_151 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_805 (nat_lit 0) (ec99905_8209_1_1846 e)

private theorem ec99905_8209_1_1859 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) ec99905_8209_1_508 ec99905_8209_1_836 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8209_1_151 ec99905_8209_1_508) (Nat.add ec99905_8209_1_806 ec99905_8209_1_836) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1543 e ec99905_8209_1_151 ec99905_8209_1_508 ec99905_8209_1_806 ec99905_8209_1_836 (ec99905_8209_1_1845 e)

private theorem ec99905_8209_1_1860 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) ec99905_8209_1_165 ec99905_8209_1_781 → @LT.lt Real Real.instLT ec99905_8209_1_484 ec99905_8209_1_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_838 ec99905_8209_1_781) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1536 e ec99905_8209_1_484 ec99905_8209_1_165 ec99905_8209_1_838 ec99905_8209_1_781 (ec99905_8209_1_1848 e)

private theorem ec99905_8209_1_1861 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8209_1_703 e))) (Nat.mul (nat_lit 65536) ec99905_8209_1_983) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1568 e (ec99905_8209_1_703 e) ec99905_8209_1_983 (nat_lit 65536) (ec99905_8209_1_1852 e)

private theorem ec99905_8209_1_1862 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) ec99905_8209_1_1334 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1325 ec99905_8209_1_1334) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1577 e ec99905_8209_1_1325 ec99905_8209_1_1334 Bool.false Bool.false (ec99905_8209_1_1854 e)

private theorem ec99905_8209_1_1863 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8209_1_49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_551) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_551 ec99905_8209_1_49 (ec99905_8209_1_1477 e) (ec99905_8209_1_1851 e)

private theorem ec99905_8209_1_1864 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) ec99905_8209_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_551) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_551 ec99905_8209_1_49 (ec99905_8209_1_1477 e) (ec99905_8209_1_1851 e)

private theorem ec99905_8209_1_1865 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_551 (ec99905_8209_1_1477 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_551 ec99905_8209_1_49 (ec99905_8209_1_1477 e) (ec99905_8209_1_1851 e)

private theorem ec99905_8209_1_1866 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8209_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1533 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23611832414348226074400)) (ec99905_8209_1_1856 e)

private theorem ec99905_8209_1_1867 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) ec99905_8209_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23611832414348226074400)) (ec99905_8209_1_1856 e)

private theorem ec99905_8209_1_1868 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8209_1_151 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_805 (nat_lit 0)) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1858 e (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_8209_1_1532 e))

private theorem ec99905_8209_1_1869 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_805 (nat_lit 0)) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1868 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec99905_8209_1_1870 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (ec99905_8209_1_523 e) ec99905_8209_1_858 → @Eq Real (ec99905_8209_1_575 e) (ec99905_8209_1_523 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_791 ec99905_8209_1_858) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1544 e (ec99905_8209_1_575 e) (ec99905_8209_1_523 e) ec99905_8209_1_791 ec99905_8209_1_858 (ec99905_8209_1_1857 e)

private theorem ec99905_8209_1_1871 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_1229 e) (ec99905_8209_1_803 e)) (Nat.add ec99905_8209_1_948 ec99905_8209_1_958) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1739 e (ec99905_8209_1_1721 e)

private theorem ec99905_8209_1_1872 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_683 e) ec99905_8209_1_160) ec99905_8209_1_1177 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8209_1_703 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_683 e) ec99905_8209_1_160) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1004 ec99905_8209_1_1177) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1572 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8209_1_703 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_683 e) ec99905_8209_1_160) ec99905_8209_1_1004 ec99905_8209_1_1177 (ec99905_8209_1_1861 e)

private theorem ec99905_8209_1_1873 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_8209_1_86)) (Nat.mul (nat_lit 18446744073709551616) ec99905_8209_1_759) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1537 e ec99905_8209_1_86 ec99905_8209_1_759 (nat_lit 18446744073709551616) (ec99905_8209_1_1866 e)

private theorem ec99905_8209_1_1874 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_8209_1_86) (Nat.mul (nat_lit 70) ec99905_8209_1_764) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1542 e ec99905_8209_1_86 ec99905_8209_1_764 (nat_lit 70) (ec99905_8209_1_1867 e)

private theorem ec99905_8209_1_1875 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.mul (Nat.succ (nat_lit 39)) ec99905_8209_1_821) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1539 e ec99905_8209_1_821 Bool.false (nat_lit 39) (ec99905_8209_1_1869 e)

private theorem ec99905_8209_1_1876 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8209_1_49)) ec99905_8209_1_973 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1576 e ec99905_8209_1_49 ec99905_8209_1_973 (ec99905_8209_1_1864 e)

private theorem ec99905_8209_1_1877 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_8209_1_49)) (Nat.mul (nat_lit 256) ec99905_8209_1_975) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1568 e ec99905_8209_1_49 ec99905_8209_1_975 (nat_lit 256) (ec99905_8209_1_1863 e)

private theorem ec99905_8209_1_1878 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_499 (ec99905_8209_1_1473 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_499 (ec99905_8209_1_683 e) (ec99905_8209_1_1473 e) (ec99905_8209_1_1865 e)

private theorem ec99905_8209_1_1879 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (ec99905_8209_1_683 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_499) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_499 (ec99905_8209_1_683 e) (ec99905_8209_1_1473 e) (ec99905_8209_1_1865 e)

private theorem ec99905_8209_1_1880 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_683 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_499) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_499 (ec99905_8209_1_683 e) (ec99905_8209_1_1473 e) (ec99905_8209_1_1865 e)

private theorem ec99905_8209_1_1881 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add (nat_lit 0) ec99905_8209_1_764) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1536 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_86 (nat_lit 0) ec99905_8209_1_764 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8209_1_1532 e)) (ec99905_8209_1_1867 e)

private theorem ec99905_8209_1_1882 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add (nat_lit 0) ec99905_8209_1_764) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1881 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_8209_1_1883 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (ec99905_8209_1_480 e) ec99905_8209_1_1008 → @LT.lt Real Real.instLT ec99905_8209_1_154 (ec99905_8209_1_480 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_790 ec99905_8209_1_1008) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1536 e ec99905_8209_1_154 (ec99905_8209_1_480 e) ec99905_8209_1_790 ec99905_8209_1_1008 (ec99905_8209_1_1873 e)

private theorem ec99905_8209_1_1884 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) ec99905_8209_1_1383 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_844 ec99905_8209_1_1383) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1540 e ec99905_8209_1_844 ec99905_8209_1_1383 Bool.false Bool.false (ec99905_8209_1_1875 e)

private theorem ec99905_8209_1_1885 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_8209_1_446) ec99905_8209_1_899 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_8209_1_49) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_8209_1_446) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_984 ec99905_8209_1_899) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1573 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_8209_1_49) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_8209_1_446) ec99905_8209_1_984 ec99905_8209_1_899 (ec99905_8209_1_1877 e)

private theorem ec99905_8209_1_1886 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8209_1_537 e) (ec99905_8209_1_489 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1022 ec99905_8209_1_862) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1665 e (ec99905_8209_1_1814 e)

private theorem ec99905_8209_1_1887 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_683 e))) ec99905_8209_1_970 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1576 e (ec99905_8209_1_683 e) ec99905_8209_1_970 (ec99905_8209_1_1879 e)

private theorem ec99905_8209_1_1888 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec99905_8209_1_683 e))) (Nat.mul (nat_lit 8) ec99905_8209_1_969) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1568 e (ec99905_8209_1_683 e) ec99905_8209_1_969 (nat_lit 8) (ec99905_8209_1_1880 e)

private theorem ec99905_8209_1_1889 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) ec99905_8209_1_160 ec99905_8209_1_870 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_683 e) ec99905_8209_1_160) (Nat.add ec99905_8209_1_970 ec99905_8209_1_870) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1571 e (ec99905_8209_1_683 e) ec99905_8209_1_160 ec99905_8209_1_970 ec99905_8209_1_870 (ec99905_8209_1_1879 e)

private theorem ec99905_8209_1_1890 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_803 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_449) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_449 (ec99905_8209_1_803 e) (ec99905_8209_1_1467 e) (ec99905_8209_1_1878 e)

private theorem ec99905_8209_1_1891 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_449 (ec99905_8209_1_1467 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_449 (ec99905_8209_1_803 e) (ec99905_8209_1_1467 e) (ec99905_8209_1_1878 e)

private theorem ec99905_8209_1_1892 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (ec99905_8209_1_803 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_449) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_449 (ec99905_8209_1_803 e) (ec99905_8209_1_1467 e) (ec99905_8209_1_1878 e)

private theorem ec99905_8209_1_1893 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.mul (Nat.succ (nat_lit 5902958103587056516979)) ec99905_8209_1_779) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1539 e ec99905_8209_1_779 Bool.true (nat_lit 5902958103587056516979) (ec99905_8209_1_1882 e)

private theorem ec99905_8209_1_1894 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (ec99905_8209_1_716 e) ec99905_8209_1_937 → @Eq Real (ec99905_8209_1_716 e) (ec99905_8209_1_701 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_970 ec99905_8209_1_937) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1569 e (ec99905_8209_1_701 e) (ec99905_8209_1_716 e) ec99905_8209_1_970 ec99905_8209_1_937 (ec99905_8209_1_1887 e)

private theorem ec99905_8209_1_1895 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (ec99905_8209_1_489 e) ec99905_8209_1_1094 → @LT.lt Real Real.instLT (ec99905_8209_1_704 e) (ec99905_8209_1_489 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_974 ec99905_8209_1_1094) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1572 e (ec99905_8209_1_704 e) (ec99905_8209_1_489 e) ec99905_8209_1_974 ec99905_8209_1_1094 (ec99905_8209_1_1888 e)

private theorem ec99905_8209_1_1896 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (ec99905_8209_1_762 e) ec99905_8209_1_1021 → @Eq Real (ec99905_8209_1_803 e) (ec99905_8209_1_762 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_954 ec99905_8209_1_1021) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1575 e (ec99905_8209_1_803 e) (ec99905_8209_1_762 e) ec99905_8209_1_954 ec99905_8209_1_1021 (ec99905_8209_1_1890 e)

private theorem ec99905_8209_1_1897 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (ec99905_8209_1_1229 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_420) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_420 (ec99905_8209_1_1229 e) (ec99905_8209_1_1443 e) (ec99905_8209_1_1891 e)

private theorem ec99905_8209_1_1898 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_420 (ec99905_8209_1_1443 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_420 (ec99905_8209_1_1229 e) (ec99905_8209_1_1443 e) (ec99905_8209_1_1891 e)

private theorem ec99905_8209_1_1899 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_1229 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_420) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_420 (ec99905_8209_1_1229 e) (ec99905_8209_1_1443 e) (ec99905_8209_1_1891 e)

private theorem ec99905_8209_1_1900 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8209_1_537 e) (ec99905_8209_1_489 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1042 ec99905_8209_1_1094) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1811 e (ec99905_8209_1_1695 e)

private theorem ec99905_8209_1_1901 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (ec99905_8209_1_803 e) ec99905_8209_1_957 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_1229 e) (ec99905_8209_1_803 e)) (Nat.add ec99905_8209_1_944 ec99905_8209_1_957) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1571 e (ec99905_8209_1_1229 e) (ec99905_8209_1_803 e) ec99905_8209_1_944 ec99905_8209_1_957 (ec99905_8209_1_1897 e)

private theorem ec99905_8209_1_1902 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_1333 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_384) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_384 (ec99905_8209_1_1333 e) (ec99905_8209_1_1349 e) (ec99905_8209_1_1898 e)

private theorem ec99905_8209_1_1903 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_384 (ec99905_8209_1_1349 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_384 (ec99905_8209_1_1333 e) (ec99905_8209_1_1349 e) (ec99905_8209_1_1898 e)

private theorem ec99905_8209_1_1904 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (ec99905_8209_1_1333 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_384) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_384 (ec99905_8209_1_1333 e) (ec99905_8209_1_1349 e) (ec99905_8209_1_1898 e)

private theorem ec99905_8209_1_1905 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (ec99905_8209_1_1215 e) ec99905_8209_1_1246 → @Eq Real (ec99905_8209_1_1229 e) (ec99905_8209_1_1215 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_946 ec99905_8209_1_1246) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1575 e (ec99905_8209_1_1229 e) (ec99905_8209_1_1215 e) ec99905_8209_1_946 ec99905_8209_1_1246 (ec99905_8209_1_1899 e)

private theorem ec99905_8209_1_1906 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_546 e) (ec99905_8209_1_241 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1093 ec99905_8209_1_1041) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1735 e (ec99905_8209_1_1776 e)

private theorem ec99905_8209_1_1907 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1093 ec99905_8209_1_1041) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1906 e (ec99905_8209_1_401 e)

private theorem ec99905_8209_1_1908 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_1033 e) (ec99905_8209_1_650 e)) (Nat.add ec99905_8209_1_1054 ec99905_8209_1_1072) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1770 e (ec99905_8209_1_1745 e)

private theorem ec99905_8209_1_1909 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_716 e) (ec99905_8209_1_701 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_968 ec99905_8209_1_888) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1725 e (ec99905_8209_1_1793 e)

private theorem ec99905_8209_1_1910 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_358 (ec99905_8209_1_1250 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_358 (ec99905_8209_1_716 e) (ec99905_8209_1_1250 e) (ec99905_8209_1_1903 e)

private theorem ec99905_8209_1_1911 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (ec99905_8209_1_716 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_358) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_358 (ec99905_8209_1_716 e) (ec99905_8209_1_1250 e) (ec99905_8209_1_1903 e)

private theorem ec99905_8209_1_1912 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_716 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_358) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_358 (ec99905_8209_1_716 e) (ec99905_8209_1_1250 e) (ec99905_8209_1_1903 e)

private theorem ec99905_8209_1_1913 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_968 ec99905_8209_1_888) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1909 e (ec99905_8209_1_688 e)

private theorem ec99905_8209_1_1914 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ (nat_lit 157286399)) ec99905_8209_1_1280) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1570 e ec99905_8209_1_1280 Bool.false (nat_lit 157286399) (ec99905_8209_1_1907 e)

private theorem ec99905_8209_1_1915 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (ec99905_8209_1_1329 e) ec99905_8209_1_1211 → @Eq Real (ec99905_8209_1_1333 e) (ec99905_8209_1_1329 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_941 ec99905_8209_1_1211) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1575 e (ec99905_8209_1_1333 e) (ec99905_8209_1_1329 e) ec99905_8209_1_941 ec99905_8209_1_1211 (ec99905_8209_1_1902 e)

private theorem ec99905_8209_1_1916 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_673 e) (ec99905_8209_1_566 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_927 ec99905_8209_1_950) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1771 e (ec99905_8209_1_1752 e)

private theorem ec99905_8209_1_1917 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_927 ec99905_8209_1_950) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1916 e (ec99905_8209_1_1076 e)

private theorem ec99905_8209_1_1918 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.mul (Nat.succ (nat_lit 39)) ec99905_8209_1_1181) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1539 e ec99905_8209_1_1181 Bool.false (nat_lit 39) (ec99905_8209_1_1913 e)

private theorem ec99905_8209_1_1919 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_1229 e) (ec99905_8209_1_1215 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_949 ec99905_8209_1_1234) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1740 e (ec99905_8209_1_1784 e)

private theorem ec99905_8209_1_1920 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_737 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_320) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_320 (ec99905_8209_1_737 e) (ec99905_8209_1_1133 e) (ec99905_8209_1_1910 e)

private theorem ec99905_8209_1_1921 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_320 (ec99905_8209_1_1133 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_320 (ec99905_8209_1_737 e) (ec99905_8209_1_1133 e) (ec99905_8209_1_1910 e)

private theorem ec99905_8209_1_1922 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (ec99905_8209_1_737 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_320) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_320 (ec99905_8209_1_737 e) (ec99905_8209_1_1133 e) (ec99905_8209_1_1910 e)

private theorem ec99905_8209_1_1923 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (ec99905_8209_1_737 e) ec99905_8209_1_924 → @Eq Real (ec99905_8209_1_737 e) (ec99905_8209_1_716 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_938 ec99905_8209_1_924) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1569 e (ec99905_8209_1_716 e) (ec99905_8209_1_737 e) ec99905_8209_1_938 ec99905_8209_1_924 (ec99905_8209_1_1912 e)

private theorem ec99905_8209_1_1924 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_8209_1_154 (ec99905_8209_1_480 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_790 ec99905_8209_1_1008) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1883 e (ec99905_8209_1_1638 e)

private theorem ec99905_8209_1_1925 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.mul (Nat.succ (nat_lit 39)) ec99905_8209_1_1184) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1539 e ec99905_8209_1_1184 Bool.false (nat_lit 39) (ec99905_8209_1_1917 e)

private theorem ec99905_8209_1_1926 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8209_1_704 e) (ec99905_8209_1_489 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_976 ec99905_8209_1_862) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1724 e (ec99905_8209_1_1814 e)

private theorem ec99905_8209_1_1927 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) ec99905_8209_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_257) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_257 ec99905_8209_1_46 (ec99905_8209_1_1081 e) (ec99905_8209_1_1921 e)

private theorem ec99905_8209_1_1928 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_257 (ec99905_8209_1_1081 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_257 ec99905_8209_1_46 (ec99905_8209_1_1081 e) (ec99905_8209_1_1921 e)

private theorem ec99905_8209_1_1929 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8209_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_257) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_257 ec99905_8209_1_46 (ec99905_8209_1_1081 e) (ec99905_8209_1_1921 e)

private theorem ec99905_8209_1_1930 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (ec99905_8209_1_1333 e) ec99905_8209_1_943 → @LT.lt Real Real.instLT (ec99905_8209_1_737 e) (ec99905_8209_1_1333 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_922 ec99905_8209_1_943) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1572 e (ec99905_8209_1_737 e) (ec99905_8209_1_1333 e) ec99905_8209_1_922 ec99905_8209_1_943 (ec99905_8209_1_1920 e)

private theorem ec99905_8209_1_1931 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_604 e) (ec99905_8209_1_575 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_981 ec99905_8209_1_788) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1683 e (ec99905_8209_1_1855 e)

private theorem ec99905_8209_1_1932 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_981 ec99905_8209_1_788) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1931 e (ec99905_8209_1_595 e)

private theorem ec99905_8209_1_1933 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) ec99905_8209_1_1169 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1200 ec99905_8209_1_1169) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1540 e ec99905_8209_1_1200 ec99905_8209_1_1169 Bool.false Bool.true (ec99905_8209_1_1925 e)

private theorem ec99905_8209_1_1934 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_8209_1_46)) (Nat.mul (nat_lit 256) ec99905_8209_1_913) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1568 e ec99905_8209_1_46 ec99905_8209_1_913 (nat_lit 256) (ec99905_8209_1_1929 e)

private theorem ec99905_8209_1_1935 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_220 (ec99905_8209_1_1005 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_220 ec99905_8209_1_48 (ec99905_8209_1_1005 e) (ec99905_8209_1_1928 e)

private theorem ec99905_8209_1_1936 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) ec99905_8209_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_220) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_220 ec99905_8209_1_48 (ec99905_8209_1_1005 e) (ec99905_8209_1_1928 e)

private theorem ec99905_8209_1_1937 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8209_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_220) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_220 ec99905_8209_1_48 (ec99905_8209_1_1005 e) (ec99905_8209_1_1928 e)

private theorem ec99905_8209_1_1938 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_694 e) (ec99905_8209_1_673 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_915 ec99905_8209_1_926) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1780 e (ec99905_8209_1_1763 e)

private theorem ec99905_8209_1_1939 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_915 ec99905_8209_1_926) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1938 e (ec99905_8209_1_682 e)

private theorem ec99905_8209_1_1940 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.mul (Nat.succ (nat_lit 39)) ec99905_8209_1_1161) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1539 e ec99905_8209_1_1161 Bool.false (nat_lit 39) (ec99905_8209_1_1932 e)

private theorem ec99905_8209_1_1941 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.mul (Nat.succ (nat_lit 39)) ec99905_8209_1_1172) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1539 e ec99905_8209_1_1172 Bool.false (nat_lit 39) (ec99905_8209_1_1939 e)

private theorem ec99905_8209_1_1942 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_109 (ec99905_8209_1_841 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_109 ec99905_8209_1_446 (ec99905_8209_1_841 e) (ec99905_8209_1_1935 e)

private theorem ec99905_8209_1_1943 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8209_1_446) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_109) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_109 ec99905_8209_1_446 (ec99905_8209_1_841 e) (ec99905_8209_1_1935 e)

private theorem ec99905_8209_1_1944 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) ec99905_8209_1_446 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_109) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_109 ec99905_8209_1_446 (ec99905_8209_1_841 e) (ec99905_8209_1_1935 e)

private theorem ec99905_8209_1_1945 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_8209_1_446) ec99905_8209_1_901 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_8209_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_8209_1_446) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_928 ec99905_8209_1_901) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1573 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_8209_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_8209_1_446) ec99905_8209_1_928 ec99905_8209_1_901 (ec99905_8209_1_1934 e)

private theorem ec99905_8209_1_1946 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8209_1_88 ec99905_8209_1_46) ec99905_8209_1_1247 → @Eq Real ec99905_8209_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8209_1_88 ec99905_8209_1_46) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_902 ec99905_8209_1_1247) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1575 e ec99905_8209_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8209_1_88 ec99905_8209_1_46) ec99905_8209_1_902 ec99905_8209_1_1247 (ec99905_8209_1_1937 e)

private theorem ec99905_8209_1_1947 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_604 e) (ec99905_8209_1_575 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1009 ec99905_8209_1_1075) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1828 e (ec99905_8209_1_1728 e)

private theorem ec99905_8209_1_1948 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1009 ec99905_8209_1_1075) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1947 e (ec99905_8209_1_595 e)

private theorem ec99905_8209_1_1949 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) ec99905_8209_1_1252 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1168 ec99905_8209_1_1252) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1540 e ec99905_8209_1_1168 ec99905_8209_1_1252 Bool.false Bool.false (ec99905_8209_1_1940 e)

private theorem ec99905_8209_1_1950 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8209_1_737 e) (ec99905_8209_1_1333 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_871 ec99905_8209_1_935) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1815 e (ec99905_8209_1_1755 e)

private theorem ec99905_8209_1_1951 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (ec99905_8209_1_232 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_61) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_61 (ec99905_8209_1_232 e) (ec99905_8209_1_691 e) (ec99905_8209_1_1942 e)

private theorem ec99905_8209_1_1952 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_61 (ec99905_8209_1_691 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_61 (ec99905_8209_1_232 e) (ec99905_8209_1_691 e) (ec99905_8209_1_1942 e)

private theorem ec99905_8209_1_1953 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_232 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_61) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_61 (ec99905_8209_1_232 e) (ec99905_8209_1_691 e) (ec99905_8209_1_1942 e)

private theorem ec99905_8209_1_1954 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_8209_1_446) (Nat.mul (nat_lit 595) ec99905_8209_1_890) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1580 e (nat_lit 595) (ec99905_8209_1_1944 e)

private theorem ec99905_8209_1_1955 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_8209_1_446) (Nat.mul (nat_lit 406) ec99905_8209_1_890) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1580 e (nat_lit 406) (ec99905_8209_1_1944 e)

private theorem ec99905_8209_1_1956 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_8209_1_446) (Nat.mul (nat_lit 1) ec99905_8209_1_890) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1580 e (nat_lit 1) (ec99905_8209_1_1944 e)

private theorem ec99905_8209_1_1957 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_8209_1_446)) (Nat.mul (nat_lit 100) ec99905_8209_1_891) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1568 e ec99905_8209_1_446 ec99905_8209_1_891 (nat_lit 100) (ec99905_8209_1_1943 e)

private theorem ec99905_8209_1_1958 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ (nat_lit 471859199)) ec99905_8209_1_1266) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1570 e ec99905_8209_1_1266 Bool.false (nat_lit 471859199) (ec99905_8209_1_1948 e)

private theorem ec99905_8209_1_1959 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) ec99905_8209_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 ec99905_8209_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e ec99905_8209_1_42 ec99905_8209_1_86 (ec99905_8209_1_623 e) (ec99905_8209_1_1952 e)

private theorem ec99905_8209_1_1960 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8209_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 ec99905_8209_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e ec99905_8209_1_42 ec99905_8209_1_86 (ec99905_8209_1_623 e) (ec99905_8209_1_1952 e)

private theorem ec99905_8209_1_1961 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e) ec99905_8209_1_42 (ec99905_8209_1_623 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1564 e ec99905_8209_1_42 ec99905_8209_1_86 (ec99905_8209_1_623 e) (ec99905_8209_1_1952 e)

private theorem ec99905_8209_1_1962 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) ec99905_8209_1_48 ec99905_8209_1_906 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_232 e) ec99905_8209_1_48) (Nat.add ec99905_8209_1_867 ec99905_8209_1_906) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1571 e (ec99905_8209_1_232 e) ec99905_8209_1_48 ec99905_8209_1_867 ec99905_8209_1_906 (ec99905_8209_1_1951 e)

private theorem ec99905_8209_1_1963 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (ec99905_8209_1_152 e) ec99905_8209_1_1088 → @LE.le Real Real.instLE (ec99905_8209_1_232 e) (ec99905_8209_1_152 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_865 ec99905_8209_1_1088) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1573 e (ec99905_8209_1_232 e) (ec99905_8209_1_152 e) ec99905_8209_1_865 ec99905_8209_1_1088 (ec99905_8209_1_1953 e)

private theorem ec99905_8209_1_1964 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) ec99905_8209_1_165 ec99905_8209_1_868 → @LT.lt Real Real.instLT ec99905_8209_1_484 ec99905_8209_1_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_904 ec99905_8209_1_868) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1572 e ec99905_8209_1_484 ec99905_8209_1_165 ec99905_8209_1_904 ec99905_8209_1_868 (ec99905_8209_1_1957 e)

private theorem ec99905_8209_1_1965 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_790 ec99905_8209_1_1008) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1924 e (ec99905_8209_1_1625 e ec_h0)

private theorem ec99905_8209_1_1966 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) ec99905_8209_1_1410 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1272 ec99905_8209_1_1410) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1577 e ec99905_8209_1_1272 ec99905_8209_1_1410 Bool.false Bool.false (ec99905_8209_1_1958 e)

private theorem ec99905_8209_1_1967 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (ec99905_8209_1_552 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1566 e (nat_lit 1) (ec99905_8209_1_552 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 348170606534222684459880447200)) (ec99905_8209_1_1961 e)

private theorem ec99905_8209_1_1968 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348170606534222684459880447200) ec99905_8209_1_840 (ec99905_8209_1_1557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_552 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1563 e (nat_lit 1) (ec99905_8209_1_552 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 348170606534222684459880447200)) (ec99905_8209_1_1961 e)

private theorem ec99905_8209_1_1969 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_8209_1_86)) (Nat.mul (nat_lit 18446744073709551616) ec99905_8209_1_859) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1568 e ec99905_8209_1_86 ec99905_8209_1_859 (nat_lit 18446744073709551616) (ec99905_8209_1_1960 e)

private theorem ec99905_8209_1_1970 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_8209_1_86) (Nat.mul (nat_lit 1048576) ec99905_8209_1_856) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1579 e (nat_lit 1048576) (ec99905_8209_1_1959 e)

private theorem ec99905_8209_1_1971 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_8209_1_86) (Nat.mul (nat_lit 70) ec99905_8209_1_856) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1579 e (nat_lit 70) (ec99905_8209_1_1959 e)

private theorem ec99905_8209_1_1972 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1325 ec99905_8209_1_1334) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1862 e (ec99905_8209_1_1726 e)

private theorem ec99905_8209_1_1973 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 23611832414348226074400) ec99905_8209_1_738 (Nat.add (Nat.add ec99905_8209_1_1511 ec99905_8209_1_1581) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 8) ec99905_8209_1_942) ec99905_8209_1_862)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (Nat.add ec99905_8209_1_1511 ec99905_8209_1_1581) s → @LE.le Real Real.instLE (ec99905_8209_1_489 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec99905_8209_1_495 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1835 e (ec99905_8209_1_1753 e)

private theorem ec99905_8209_1_1974 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 23611832414348226074400) ec99905_8209_1_738 (Nat.add (Nat.add ec99905_8209_1_1511 ec99905_8209_1_1581) (Nat.mul (Nat.succ (nat_lit 9)) (Nat.add (Nat.mul (nat_lit 8) ec99905_8209_1_942) ec99905_8209_1_862)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (Nat.add ec99905_8209_1_1511 ec99905_8209_1_1581) s → @LE.le Real Real.instLE (ec99905_8209_1_489 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec99905_8209_1_495 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1973 e (nat_lit 9)

private theorem ec99905_8209_1_1975 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.mul (Nat.succ (nat_lit 319)) ec99905_8209_1_1171) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1539 e ec99905_8209_1_1171 Bool.true (nat_lit 319) (ec99905_8209_1_1965 e ec_h0)

private theorem ec99905_8209_1_1976 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (Nat.add ec99905_8209_1_1511 ec99905_8209_1_1581) s → @LE.le Real Real.instLE (ec99905_8209_1_489 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec99905_8209_1_495 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1974 e ((by decide +kernel))

private theorem ec99905_8209_1_1977 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (Nat.add ec99905_8209_1_1511 ec99905_8209_1_1581) Bool.true → @LE.le Real Real.instLE (ec99905_8209_1_489 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec99905_8209_1_495 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1976 e Bool.true

private theorem ec99905_8209_1_1978 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8209_1_704 e) (ec99905_8209_1_489 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_974 ec99905_8209_1_1094) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1895 e (ec99905_8209_1_1695 e)

private theorem ec99905_8209_1_1979 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add (nat_lit 0) ec99905_8209_1_856) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1572 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_86 (nat_lit 0) ec99905_8209_1_856 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8209_1_1567 e)) (ec99905_8209_1_1959 e)

private theorem ec99905_8209_1_1980 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add (nat_lit 0) ec99905_8209_1_856) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1979 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_8209_1_1981 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) ec99905_8209_1_506 ec99905_8209_1_905 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_552 e) ec99905_8209_1_506) (Nat.add ec99905_8209_1_852 ec99905_8209_1_905) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1571 e (ec99905_8209_1_552 e) ec99905_8209_1_506 ec99905_8209_1_852 ec99905_8209_1_905 (ec99905_8209_1_1967 e)

private theorem ec99905_8209_1_1982 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (ec99905_8209_1_480 e) ec99905_8209_1_1032 → @LT.lt Real Real.instLT ec99905_8209_1_154 (ec99905_8209_1_480 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_866 ec99905_8209_1_1032) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1572 e ec99905_8209_1_154 (ec99905_8209_1_480 e) ec99905_8209_1_866 ec99905_8209_1_1032 (ec99905_8209_1_1969 e)

private theorem ec99905_8209_1_1983 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_232 e) ec99905_8209_1_48) ec99905_8209_1_1154 → @Eq Real (ec99905_8209_1_552 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_232 e) ec99905_8209_1_48) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_847 ec99905_8209_1_1154) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1575 e (ec99905_8209_1_552 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_232 e) ec99905_8209_1_48) ec99905_8209_1_847 ec99905_8209_1_1154 (ec99905_8209_1_1968 e)

private theorem ec99905_8209_1_1984 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) ec99905_8209_1_1262 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1175 ec99905_8209_1_1262) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1540 e ec99905_8209_1_1175 ec99905_8209_1_1262 Bool.true Bool.false (ec99905_8209_1_1975 e ec_h0)

private theorem ec99905_8209_1_1985 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) ec99905_8209_1_1412 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1431 ec99905_8209_1_1412) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1577 e ec99905_8209_1_1431 ec99905_8209_1_1412 Bool.false Bool.false (ec99905_8209_1_1972 e)

private theorem ec99905_8209_1_1986 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1418 e) (Nat.add ec99905_8209_1_1284 ec99905_8209_1_1366) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1796 e (ec99905_8209_1_1810 e ec_h0)

private theorem ec99905_8209_1_1987 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_737 e) (ec99905_8209_1_716 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_884 ec99905_8209_1_869) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1802 e (ec99905_8209_1_1805 e)

private theorem ec99905_8209_1_1988 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ (nat_lit 87042651633555671092862177279)) ec99905_8209_1_873) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1570 e ec99905_8209_1_873 Bool.true (nat_lit 87042651633555671092862177279) (ec99905_8209_1_1980 e)

private theorem ec99905_8209_1_1989 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_884 ec99905_8209_1_869) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1987 e (ec99905_8209_1_728 e)

private theorem ec99905_8209_1_1990 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.mul (Nat.succ (nat_lit 39)) ec99905_8209_1_1150) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1539 e ec99905_8209_1_1150 Bool.false (nat_lit 39) (ec99905_8209_1_1989 e)

private theorem ec99905_8209_1_1991 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) ec99905_8209_1_1158 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_896 ec99905_8209_1_1158) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1577 e ec99905_8209_1_896 ec99905_8209_1_1158 Bool.true Bool.true (ec99905_8209_1_1988 e)

private theorem ec99905_8209_1_1992 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_762 e) (ec99905_8209_1_534 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1020 ec99905_8209_1_1040) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1817 e (ec99905_8209_1_1800 e)

private theorem ec99905_8209_1_1993 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1020 ec99905_8209_1_1040) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1992 e (ec99905_8209_1_1140 e)

private theorem ec99905_8209_1_1994 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8209_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_8209_1_50) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_846 ec99905_8209_1_914) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1824 e (ec99905_8209_1_1790 e)

private theorem ec99905_8209_1_1995 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_846 ec99905_8209_1_914) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1994 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel)))

private theorem ec99905_8209_1_1996 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) ec99905_8209_1_1196 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1156 ec99905_8209_1_1196) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1540 e ec99905_8209_1_1156 ec99905_8209_1_1196 Bool.false Bool.false (ec99905_8209_1_1990 e)

private theorem ec99905_8209_1_1997 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ (nat_lit 471859199)) ec99905_8209_1_1261) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1570 e ec99905_8209_1_1261 Bool.false (nat_lit 471859199) (ec99905_8209_1_1993 e)

private theorem ec99905_8209_1_1998 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_1333 e) (ec99905_8209_1_1329 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_936 ec99905_8209_1_1208) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1764 e (ec99905_8209_1_1871 e)

private theorem ec99905_8209_1_1999 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_694 e) ec99905_8209_1_506) (Nat.add ec99905_8209_1_912 ec99905_8209_1_837) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1779 e (ec99905_8209_1_1849 e)

private theorem ec99905_8209_1_2000 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.mul (Nat.succ (nat_lit 39)) ec99905_8209_1_1149) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1539 e ec99905_8209_1_1149 Bool.false (nat_lit 39) (ec99905_8209_1_1995 e)

private theorem ec99905_8209_1_2001 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8209_1_50 ec99905_8209_1_446 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_900 ec99905_8209_1_820) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1791 e (ec99905_8209_1_1840 e)

private theorem ec99905_8209_1_2002 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_900 ec99905_8209_1_820) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2001 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec99905_8209_1_2003 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1022 ec99905_8209_1_862) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1886 e (ec99905_8209_1_1751 e ec_h0)

private theorem ec99905_8209_1_2004 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.mul (Nat.succ (nat_lit 79)) ec99905_8209_1_1138) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1539 e ec99905_8209_1_1138 Bool.false (nat_lit 79) (ec99905_8209_1_2002 e)

private theorem ec99905_8209_1_2005 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8209_1_88 ec99905_8209_1_46) (Nat.add ec99905_8209_1_1105 ec99905_8209_1_917) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1702 e (ec99905_8209_1_1927 e)

private theorem ec99905_8209_1_2006 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) ec99905_8209_1_1281 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1265 ec99905_8209_1_1281) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1577 e ec99905_8209_1_1265 ec99905_8209_1_1281 Bool.false Bool.false (ec99905_8209_1_1997 e)

private theorem ec99905_8209_1_2007 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) ec99905_8209_1_1174 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1155 ec99905_8209_1_1174) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1540 e ec99905_8209_1_1155 ec99905_8209_1_1174 Bool.false Bool.false (ec99905_8209_1_2000 e)

private theorem ec99905_8209_1_2008 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.mul (Nat.succ (nat_lit 24)) ec99905_8209_1_1202) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1539 e ec99905_8209_1_1202 Bool.true (nat_lit 24) (ec99905_8209_1_2003 e ec_h0)

private theorem ec99905_8209_1_2009 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_1033 e) ec99905_8209_1_72)) (Nat.add ec99905_8209_1_1045 ec99905_8209_1_973) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1769 e (ec99905_8209_1_1876 e)

private theorem ec99905_8209_1_2010 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (ec99905_8209_1_1016 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_8209_1_678 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 9671406556917033398698040) ec99905_8209_1_379 (ec99905_8209_1_1411 e) (Nat.add ec99905_8209_1_1284 ec99905_8209_1_1366) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (ec99905_8209_1_1016 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_8209_1_678 e)) (Nat.mul (nat_lit 1) ec99905_8209_1_580) (Nat.mul (nat_lit 5) ec99905_8209_1_554) (ec99905_8209_1_1421 e (ec99905_8209_1_1016 e) ec99905_8209_1_580 (nat_lit 1) (ec99905_8209_1_1415 e ec99905_8209_1_188 (ec99905_8209_1_1016 e) (ec99905_8209_1_1203 e) (ec99905_8209_1_1586 e))) (ec99905_8209_1_1427 e (ec99905_8209_1_678 e) ec99905_8209_1_554 (nat_lit 5) (ec99905_8209_1_1417 e ec99905_8209_1_139 (ec99905_8209_1_678 e) (ec99905_8209_1_1096 e) (ec99905_8209_1_1594 e))) (nat_lit 0) ((by decide +kernel)) Bool.true (ec99905_8209_1_1986 e ec_h0)

private theorem ec99905_8209_1_2011 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_703 e) (ec99905_8209_1_589 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1051 ec99905_8209_1_985) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1797 e (ec99905_8209_1_1853 e)

private theorem ec99905_8209_1_2012 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1051 ec99905_8209_1_985) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2011 e (ec99905_8209_1_651 e)

private theorem ec99905_8209_1_2013 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) ec99905_8209_1_1388 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1143 ec99905_8209_1_1388) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1540 e ec99905_8209_1_1143 ec99905_8209_1_1388 Bool.false Bool.true (ec99905_8209_1_2004 e)

private theorem ec99905_8209_1_2014 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8209_1_50 ec99905_8209_1_446 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1100 ec99905_8209_1_890) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1684 e (ec99905_8209_1_1944 e)

private theorem ec99905_8209_1_2015 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1100 ec99905_8209_1_890) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2014 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec99905_8209_1_2016 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) ec99905_8209_1_1400 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1206 ec99905_8209_1_1400) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1540 e ec99905_8209_1_1206 ec99905_8209_1_1400 Bool.true Bool.true (ec99905_8209_1_2008 e ec_h0)

private theorem ec99905_8209_1_2017 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (ec99905_8209_1_694 e) ec99905_8209_1_1106 → @LE.le Real Real.instLE (ec99905_8209_1_1037 e ec99905_8209_1_72) (ec99905_8209_1_694 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1249 ec99905_8209_1_1106) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1573 e (ec99905_8209_1_1037 e ec99905_8209_1_72) (ec99905_8209_1_694 e) ec99905_8209_1_1249 ec99905_8209_1_1106 (ec99905_8209_1_2009 e)

private theorem ec99905_8209_1_2018 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ (nat_lit 13107199)) ec99905_8209_1_1253) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1570 e ec99905_8209_1_1253 Bool.false (nat_lit 13107199) (ec99905_8209_1_2012 e)

private theorem ec99905_8209_1_2019 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1042 ec99905_8209_1_1094) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1900 e (ec99905_8209_1_1751 e ec_h0)

private theorem ec99905_8209_1_2020 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_903 e) ec99905_8209_1_47) (Nat.add ec99905_8209_1_831 ec99905_8209_1_848) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1841 e (ec99905_8209_1_1823 e)

private theorem ec99905_8209_1_2021 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ (nat_lit 471859199)) ec99905_8209_1_1241) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1570 e ec99905_8209_1_1241 Bool.false (nat_lit 471859199) (ec99905_8209_1_2015 e)

private theorem ec99905_8209_1_2022 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_1157 e) (ec99905_8209_1_604 e)) (Nat.add ec99905_8209_1_1000 ec99905_8209_1_1007) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1843 e (ec99905_8209_1_1820 e)

private theorem ec99905_8209_1_2023 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ (nat_lit 353894374)) ec99905_8209_1_1278) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1570 e ec99905_8209_1_1278 Bool.true (nat_lit 353894374) (ec99905_8209_1_2019 e ec_h0)

private theorem ec99905_8209_1_2024 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) ec99905_8209_1_1341 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1245 ec99905_8209_1_1341) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1577 e ec99905_8209_1_1245 ec99905_8209_1_1341 Bool.false Bool.false (ec99905_8209_1_2021 e)

private theorem ec99905_8209_1_2025 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_575 e) (ec99905_8209_1_523 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_791 ec99905_8209_1_858) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1870 e (ec99905_8209_1_1812 e)

private theorem ec99905_8209_1_2026 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_791 ec99905_8209_1_858) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2025 e (ec99905_8209_1_521 e)

private theorem ec99905_8209_1_2027 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.mul (Nat.succ (nat_lit 39)) ec99905_8209_1_1118) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1539 e ec99905_8209_1_1118 Bool.false (nat_lit 39) (ec99905_8209_1_2026 e)

private theorem ec99905_8209_1_2028 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8209_1_232 e) (ec99905_8209_1_152 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_865 ec99905_8209_1_1088) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1963 e (ec99905_8209_1_1714 e)

private theorem ec99905_8209_1_2029 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) ec99905_8209_1_1379 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1126 ec99905_8209_1_1379) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1540 e ec99905_8209_1_1126 ec99905_8209_1_1379 Bool.false Bool.false (ec99905_8209_1_2027 e)

private theorem ec99905_8209_1_2030 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_1016 e)) ec99905_8209_1_72) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_678 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1636 e (ec99905_8209_1_2010 e ec_h0)

private theorem ec99905_8209_1_2031 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_865 ec99905_8209_1_1088) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_2028 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false (ec99905_8209_1_171 e) (ec99905_8209_1_98 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec99905_8209_1_63 e) (ec99905_8209_1_29 e) (@OAI.NumberTheory.Transcendence.Mobile.Config.Valid.b_le (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.valid e))) (ec99905_8209_1_99 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_152 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_478 (ec99905_8209_1_152 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_424 ec99905_8209_1_478 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec99905_8209_1_77 ec99905_8209_1_659 (Nat.add ec99905_8209_1_303 ec99905_8209_1_422) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_424 (nat_lit 0) (ec99905_8209_1_100 ec99905_8209_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec99905_8209_1_706) (ec99905_8209_1_712 ec99905_8209_1_10 ec99905_8209_1_424 ec99905_8209_1_262 ec99905_8209_1_711) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec99905_8209_1_706 ec99905_8209_1_303 ec99905_8209_1_422 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec99905_8209_1_706 ec99905_8209_1_210 Bool.true (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_8209_1_706 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_86 (nat_lit 0) ec99905_8209_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec99905_8209_1_706) (ec99905_8209_1_709 (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec99905_8209_1_1130) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec99905_8209_1_706 ec99905_8209_1_162 ec99905_8209_1_424 ec99905_8209_1_212 ec99905_8209_1_184 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_8209_1_706 ec99905_8209_1_86 ec99905_8209_1_132 (nat_lit 100) (ec99905_8209_1_712 (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec99905_8209_1_1130)) (ec99905_8209_1_709 ec99905_8209_1_10 ec99905_8209_1_424 ec99905_8209_1_262 ec99905_8209_1_711) ec99905_8209_1_635))) ec99905_8209_1_864) (ec99905_8209_1_795 e ec_h0))))

private theorem ec99905_8209_1_2032 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8209_1_151 ec99905_8209_1_508) (Nat.add ec99905_8209_1_806 ec99905_8209_1_836) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1859 e (ec99905_8209_1_1847 e)

private theorem ec99905_8209_1_2033 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_803 e) (ec99905_8209_1_762 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_954 ec99905_8209_1_1021) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1896 e (ec99905_8209_1_1808 e)

private theorem ec99905_8209_1_2034 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_954 ec99905_8209_1_1021) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2033 e (ec99905_8209_1_778 e)

private theorem ec99905_8209_1_2035 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_1033 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_903 e) ec99905_8209_1_47) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1019 ec99905_8209_1_1128) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1622 e (ec99905_8209_1_2020 e)

private theorem ec99905_8209_1_2036 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ (nat_lit 471859199)) ec99905_8209_1_1233) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1570 e ec99905_8209_1_1233 Bool.false (nat_lit 471859199) (ec99905_8209_1_2031 e ec_h0)

private theorem ec99905_8209_1_2037 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1168 ec99905_8209_1_1252) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1949 e (ec99905_8209_1_1748 e)

private theorem ec99905_8209_1_2038 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ (nat_lit 471859199)) ec99905_8209_1_1237) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1570 e ec99905_8209_1_1237 Bool.false (nat_lit 471859199) (ec99905_8209_1_2034 e)

private theorem ec99905_8209_1_2039 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8209_1_1037 e ec99905_8209_1_72) (ec99905_8209_1_694 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1249 ec99905_8209_1_1106) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2017 e (ec99905_8209_1_1651 e)

private theorem ec99905_8209_1_2040 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) ec99905_8209_1_1279 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1235 ec99905_8209_1_1279) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1577 e ec99905_8209_1_1235 ec99905_8209_1_1279 Bool.false Bool.true (ec99905_8209_1_2036 e ec_h0)

private theorem ec99905_8209_1_2041 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) ec99905_8209_1_1259 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1243 ec99905_8209_1_1259) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1577 e ec99905_8209_1_1243 ec99905_8209_1_1259 Bool.false Bool.false (ec99905_8209_1_2038 e)

private theorem ec99905_8209_1_2042 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_8209_1_484 ec99905_8209_1_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_838 ec99905_8209_1_781) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1860 e (ec99905_8209_1_1874 e)

private theorem ec99905_8209_1_2043 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_838 ec99905_8209_1_781) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2042 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec99905_8209_1_2044 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.mul (Nat.succ (nat_lit 1)) ec99905_8209_1_1104) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1539 e ec99905_8209_1_1104 Bool.true (nat_lit 1) (ec99905_8209_1_2043 e)

private theorem ec99905_8209_1_2045 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8209_1_650 e) (ec99905_8209_1_216 ec99905_8209_1_508) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1030 ec99905_8209_1_1107) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1541 e (ec99905_8209_1_650 e) (ec99905_8209_1_216 ec99905_8209_1_508) ec99905_8209_1_1030 ec99905_8209_1_1107 (ec99905_8209_1_1533 e ec99905_8209_1_734 (ec99905_8209_1_650 e) (ec99905_8209_1_1526 e) (ec99905_8209_1_1535 e)) (ec99905_8209_1_2032 e)

private theorem ec99905_8209_1_2046 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1019 ec99905_8209_1_1128) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2035 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_8209_1_1016 e) (ec99905_8209_1_885 e) Bool.false (nat_lit 4) (nat_lit 1) (ec99905_8209_1_1011 e) ((by decide +kernel))).1 (ec99905_8209_1_1604 e))

private theorem ec99905_8209_1_2047 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) ec99905_8209_1_815 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1113 ec99905_8209_1_815) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1540 e ec99905_8209_1_1113 ec99905_8209_1_815 Bool.true Bool.true (ec99905_8209_1_2044 e)

private theorem ec99905_8209_1_2048 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.mul (Nat.succ (nat_lit 39)) ec99905_8209_1_1308) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1539 e ec99905_8209_1_1308 Bool.false (nat_lit 39) (ec99905_8209_1_2046 e)

private theorem ec99905_8209_1_2049 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) ec99905_8209_1_1355 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1327 ec99905_8209_1_1355) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1540 e ec99905_8209_1_1327 ec99905_8209_1_1355 Bool.false Bool.false (ec99905_8209_1_2048 e)

private theorem ec99905_8209_1_2050 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_1157 e) (ec99905_8209_1_1147 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_998 ec99905_8209_1_1276) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1850 e (ec99905_8209_1_1908 e)

private theorem ec99905_8209_1_2051 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_976 ec99905_8209_1_862) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1926 e (ec99905_8209_1_1834 e ec_h0)

private theorem ec99905_8209_1_2052 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1245 ec99905_8209_1_1341) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2024 e (ec99905_8209_1_1703 e)

private theorem ec99905_8209_1_2053 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.mul (Nat.succ (nat_lit 4)) ec99905_8209_1_1178) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1539 e ec99905_8209_1_1178 Bool.true (nat_lit 4) (ec99905_8209_1_2051 e ec_h0)

private theorem ec99905_8209_1_2054 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_8209_1_154 (ec99905_8209_1_480 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_866 ec99905_8209_1_1032) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1982 e (ec99905_8209_1_1788 e)

private theorem ec99905_8209_1_2055 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) ec99905_8209_1_1288 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1183 ec99905_8209_1_1288) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1540 e ec99905_8209_1_1183 ec99905_8209_1_1288 Bool.true Bool.false (ec99905_8209_1_2053 e ec_h0)

private theorem ec99905_8209_1_2056 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_1229 e) (ec99905_8209_1_803 e)) (Nat.add ec99905_8209_1_944 ec99905_8209_1_957) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1901 e (ec99905_8209_1_1892 e)

private theorem ec99905_8209_1_2057 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_716 e) (ec99905_8209_1_701 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_970 ec99905_8209_1_937) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1894 e (ec99905_8209_1_1911 e)

private theorem ec99905_8209_1_2058 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_970 ec99905_8209_1_937) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2057 e (ec99905_8209_1_688 e)

private theorem ec99905_8209_1_2059 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ (nat_lit 471859199)) ec99905_8209_1_1204) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1570 e ec99905_8209_1_1204 Bool.false (nat_lit 471859199) (ec99905_8209_1_2058 e)

private theorem ec99905_8209_1_2060 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_974 ec99905_8209_1_1094) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1978 e (ec99905_8209_1_1834 e ec_h0)

private theorem ec99905_8209_1_2061 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ (nat_lit 58982424)) ec99905_8209_1_1263) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1570 e ec99905_8209_1_1263 Bool.true (nat_lit 58982424) (ec99905_8209_1_2060 e ec_h0)

private theorem ec99905_8209_1_2062 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_866 ec99905_8209_1_1032) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_2054 e (ec99905_8209_1_1625 e ec_h0)

private theorem ec99905_8209_1_2063 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ (nat_lit 4718591599)) ec99905_8209_1_1210) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1570 e ec99905_8209_1_1210 Bool.true (nat_lit 4718591599) (ec99905_8209_1_2062 e ec_h0)

private theorem ec99905_8209_1_2064 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_8209_1_49) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_8209_1_446) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_984 ec99905_8209_1_899) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1885 e (ec99905_8209_1_1954 e)

private theorem ec99905_8209_1_2065 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_984 ec99905_8209_1_899) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2064 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_8209_1_2066 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8209_1_737 e) (ec99905_8209_1_1333 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_922 ec99905_8209_1_943) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1930 e (ec99905_8209_1_1904 e)

private theorem ec99905_8209_1_2067 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ (nat_lit 1843199)) ec99905_8209_1_1201) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1570 e ec99905_8209_1_1201 Bool.false (nat_lit 1843199) (ec99905_8209_1_2065 e)

private theorem ec99905_8209_1_2068 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) ec99905_8209_1_1282 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1213 ec99905_8209_1_1282) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1577 e ec99905_8209_1_1213 ec99905_8209_1_1282 Bool.true Bool.true (ec99905_8209_1_2063 e ec_h0)

private theorem ec99905_8209_1_2069 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_737 e) (ec99905_8209_1_716 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_938 ec99905_8209_1_924) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1923 e (ec99905_8209_1_1922 e)

private theorem ec99905_8209_1_2070 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_938 ec99905_8209_1_924) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2069 e (ec99905_8209_1_728 e)

private theorem ec99905_8209_1_2071 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8209_1_903 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_694 e) ec99905_8209_1_506) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_834 ec99905_8209_1_1146) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1842 e (ec99905_8209_1_1999 e)

private theorem ec99905_8209_1_2072 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ (nat_lit 471859199)) ec99905_8209_1_1176) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1570 e ec99905_8209_1_1176 Bool.false (nat_lit 471859199) (ec99905_8209_1_2070 e)

private theorem ec99905_8209_1_2073 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_683 e) ec99905_8209_1_160) (Nat.add ec99905_8209_1_970 ec99905_8209_1_870) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1889 e (ec99905_8209_1_1970 e)

private theorem ec99905_8209_1_2074 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) ec99905_8209_1_1212 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1182 ec99905_8209_1_1212) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1577 e ec99905_8209_1_1182 ec99905_8209_1_1212 Bool.false Bool.false (ec99905_8209_1_2072 e)

private theorem ec99905_8209_1_2075 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1236 ec99905_8209_1_1394) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1816 e (ec99905_8209_1_2037 e)

private theorem ec99905_8209_1_2076 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_232 e) ec99905_8209_1_48) (Nat.add ec99905_8209_1_867 ec99905_8209_1_906) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1962 e (ec99905_8209_1_1936 e)

private theorem ec99905_8209_1_2077 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_8209_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_8209_1_446) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_928 ec99905_8209_1_901) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1945 e (ec99905_8209_1_1955 e)

private theorem ec99905_8209_1_2078 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_928 ec99905_8209_1_901) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2077 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_8209_1_2079 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ (nat_lit 1843199)) ec99905_8209_1_1164) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1570 e ec99905_8209_1_1164 Bool.false (nat_lit 1843199) (ec99905_8209_1_2078 e)

private theorem ec99905_8209_1_2080 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) ec99905_8209_1_1409 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1446 ec99905_8209_1_1409) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1540 e ec99905_8209_1_1446 ec99905_8209_1_1409 Bool.false Bool.false (ec99905_8209_1_2075 e)

private theorem ec99905_8209_1_2081 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) ec99905_8209_1_1205 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1173 ec99905_8209_1_1205) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1577 e ec99905_8209_1_1173 ec99905_8209_1_1205 Bool.false Bool.false (ec99905_8209_1_2079 e)

private theorem ec99905_8209_1_2082 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1156 ec99905_8209_1_1196) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1996 e (ec99905_8209_1_1918 e)

private theorem ec99905_8209_1_2083 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1265 ec99905_8209_1_1281) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2006 e (ec99905_8209_1_1914 e)

private theorem ec99905_8209_1_2084 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_552 e) ec99905_8209_1_506) (Nat.add ec99905_8209_1_852 ec99905_8209_1_905) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1981 e (ec99905_8209_1_1956 e)

private theorem ec99905_8209_1_2085 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_8209_1_484 ec99905_8209_1_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_904 ec99905_8209_1_868) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1964 e (ec99905_8209_1_1971 e)

private theorem ec99905_8209_1_2086 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_904 ec99905_8209_1_868) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2085 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec99905_8209_1_2087 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_1229 e) (ec99905_8209_1_1215 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_946 ec99905_8209_1_1246) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1905 e (ec99905_8209_1_2022 e)

private theorem ec99905_8209_1_2088 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ (nat_lit 27887615)) ec99905_8209_1_1153) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1570 e ec99905_8209_1_1153 Bool.true (nat_lit 27887615) (ec99905_8209_1_2086 e)

private theorem ec99905_8209_1_2089 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1155 ec99905_8209_1_1174) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2007 e (ec99905_8209_1_1941 e)

private theorem ec99905_8209_1_2090 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8209_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8209_1_88 ec99905_8209_1_46) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_902 ec99905_8209_1_1247) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1946 e (ec99905_8209_1_2005 e)

private theorem ec99905_8209_1_2091 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_902 ec99905_8209_1_1247) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2090 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 6) (nat_lit 1) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec99905_8209_1_2092 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ (nat_lit 471859199)) ec99905_8209_1_1350) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1570 e ec99905_8209_1_1350 Bool.false (nat_lit 471859199) (ec99905_8209_1_2091 e)

private theorem ec99905_8209_1_2093 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_834 ec99905_8209_1_1146) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_2071 e (ec99905_8209_1_1744 e ec_h0)

private theorem ec99905_8209_1_2094 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) ec99905_8209_1_1391 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1354 ec99905_8209_1_1391) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1577 e ec99905_8209_1_1354 ec99905_8209_1_1391 Bool.false Bool.false (ec99905_8209_1_2092 e)

private theorem ec99905_8209_1_2095 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.mul (Nat.succ (nat_lit 39)) ec99905_8209_1_1258) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1539 e ec99905_8209_1_1258 Bool.false (nat_lit 39) (ec99905_8209_1_2093 e ec_h0)

private theorem ec99905_8209_1_2096 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1113 ec99905_8209_1_815) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2047 e (ec99905_8209_1_1893 e)

private theorem ec99905_8209_1_2097 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) ec99905_8209_1_1397 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1231 ec99905_8209_1_1397) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1540 e ec99905_8209_1_1231 ec99905_8209_1_1397 Bool.true Bool.false (ec99905_8209_1_2096 e)

private theorem ec99905_8209_1_2098 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_1333 e) (ec99905_8209_1_1329 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_941 ec99905_8209_1_1211) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1915 e (ec99905_8209_1_2056 e)

private theorem ec99905_8209_1_2099 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8209_1_650 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_552 e) ec99905_8209_1_506) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1071 ec99905_8209_1_1144) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1757 e (ec99905_8209_1_2084 e)

private theorem ec99905_8209_1_2100 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8209_1_703 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_683 e) ec99905_8209_1_160) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1004 ec99905_8209_1_1177) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1872 e (ec99905_8209_1_2073 e)

private theorem ec99905_8209_1_2101 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1004 ec99905_8209_1_1177) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2100 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_8209_1_683 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_8209_1_480 e) ec99905_8209_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 6))).1)

private theorem ec99905_8209_1_2102 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ (nat_lit 199)) ec99905_8209_1_1343) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1570 e ec99905_8209_1_1343 Bool.true (nat_lit 199) (ec99905_8209_1_2101 e)

private theorem ec99905_8209_1_2103 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1431 ec99905_8209_1_1412) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1985 e (ec99905_8209_1_2052 e)

private theorem ec99905_8209_1_2104 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1243 ec99905_8209_1_1259) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2041 e (ec99905_8209_1_2018 e)

private theorem ec99905_8209_1_2105 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1249 ec99905_8209_1_1106) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_2039 e (ec99905_8209_1_2030 e ec_h0)

private theorem ec99905_8209_1_2106 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.mul (Nat.succ (nat_lit 471859199)) ec99905_8209_1_1387) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1570 e ec99905_8209_1_1387 Bool.false (nat_lit 471859199) (ec99905_8209_1_2105 e ec_h0)

private theorem ec99905_8209_1_2107 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_844 ec99905_8209_1_1383) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1884 e (ec99905_8209_1_2082 e)

private theorem ec99905_8209_1_2108 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8209_1_552 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_232 e) ec99905_8209_1_48) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_847 ec99905_8209_1_1154) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1983 e (ec99905_8209_1_2076 e)

private theorem ec99905_8209_1_2109 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1213 ec99905_8209_1_1282) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_2068 e ec_h0 (ec99905_8209_1_2023 e ec_h0)

private theorem ec99905_8209_1_2110 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1272 ec99905_8209_1_1410) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1966 e (ec99905_8209_1_2083 e)

private theorem ec99905_8209_1_2111 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) ec99905_8209_1_1479 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1458 ec99905_8209_1_1479) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1577 e ec99905_8209_1_1458 ec99905_8209_1_1479 Bool.false Bool.false (ec99905_8209_1_2110 e)

private theorem ec99905_8209_1_2112 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_896 ec99905_8209_1_1158) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1991 e (ec99905_8209_1_2088 e)

private theorem ec99905_8209_1_2113 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1175 ec99905_8209_1_1262) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1984 e ec_h0 (ec99905_8209_1_2095 e ec_h0)

private theorem ec99905_8209_1_2114 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1126 ec99905_8209_1_1379) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2029 e (ec99905_8209_1_2089 e)

private theorem ec99905_8209_1_2115 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1182 ec99905_8209_1_1212) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2074 e (ec99905_8209_1_2059 e)

private theorem ec99905_8209_1_2116 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) ec99905_8209_1_1401 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1392 ec99905_8209_1_1401) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1577 e ec99905_8209_1_1392 ec99905_8209_1_1401 Bool.false Bool.false (ec99905_8209_1_2115 e)

private theorem ec99905_8209_1_2117 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1173 ec99905_8209_1_1205) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2081 e (ec99905_8209_1_2067 e)

private theorem ec99905_8209_1_2118 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1235 ec99905_8209_1_1279) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_2040 e ec_h0 (ec99905_8209_1_2112 e)

private theorem ec99905_8209_1_2119 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) ec99905_8209_1_1466 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1406 ec99905_8209_1_1466) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1577 e ec99905_8209_1_1406 ec99905_8209_1_1466 Bool.true Bool.false (ec99905_8209_1_2118 e ec_h0)

private theorem ec99905_8209_1_2120 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1231 ec99905_8209_1_1397) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2097 e (ec99905_8209_1_2107 e)

private theorem ec99905_8209_1_2121 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) ec99905_8209_1_1481 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1450 ec99905_8209_1_1481) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1540 e ec99905_8209_1_1450 ec99905_8209_1_1481 Bool.true Bool.false (ec99905_8209_1_2120 e)

private theorem ec99905_8209_1_2122 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1446 ec99905_8209_1_1409) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2080 e (ec99905_8209_1_2114 e)

private theorem ec99905_8209_1_2123 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1458 ec99905_8209_1_1479) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2111 e (ec99905_8209_1_2103 e)

private theorem ec99905_8209_1_2124 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1354 ec99905_8209_1_1391) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2094 e (ec99905_8209_1_2117 e)

private theorem ec99905_8209_1_2125 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) ec99905_8209_1_1480 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1453 ec99905_8209_1_1480) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1577 e ec99905_8209_1_1453 ec99905_8209_1_1480 Bool.false Bool.true (ec99905_8209_1_2124 e)

private theorem ec99905_8209_1_2126 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1392 ec99905_8209_1_1401) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2116 e (ec99905_8209_1_2104 e)

private theorem ec99905_8209_1_2127 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1450 ec99905_8209_1_1481) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_2121 e (ec99905_8209_1_2122 e)

private theorem ec99905_8209_1_2128 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) ec99905_8209_1_1581 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1511 ec99905_8209_1_1581) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1540 e ec99905_8209_1_1511 ec99905_8209_1_1581 Bool.true Bool.true (ec99905_8209_1_2127 e)

private theorem ec99905_8209_1_2129 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1406 ec99905_8209_1_1466) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_2119 e ec_h0 (ec99905_8209_1_2126 e)

private theorem ec99905_8209_1_2130 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) ec99905_8209_1_1512 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1491 ec99905_8209_1_1512) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1577 e ec99905_8209_1_1491 ec99905_8209_1_1512 Bool.true Bool.false (ec99905_8209_1_2129 e ec_h0)

private theorem ec99905_8209_1_2131 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1491 ec99905_8209_1_1512) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_2130 e ec_h0 (ec99905_8209_1_2123 e)

private theorem ec99905_8209_1_2132 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) ec99905_8209_1_1589 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1567 e) (Nat.add ec99905_8209_1_1584 ec99905_8209_1_1589) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1577 e ec99905_8209_1_1584 ec99905_8209_1_1589 Bool.true Bool.true (ec99905_8209_1_2131 e ec_h0)

private theorem ec99905_8209_1_2133 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_910 e ec_h0

private theorem ec99905_8209_1_2134 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8209_1_1332 e) (ec99905_8209_1_727 e)) → @LT.lt Real Real.instLT (ec99905_8209_1_727 e) (ec99905_8209_1_1332 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8209_1_1332 e) (ec99905_8209_1_727 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec99905_8209_1_1332 e) (ec99905_8209_1_727 e) h

private theorem ec99905_8209_1_2135 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8209_1_1332 e) (ec99905_8209_1_727 e)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_727 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_1332 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8209_1_1332 e) (ec99905_8209_1_727 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec99905_8209_1_727 e) (ec99905_8209_1_1332 e) (ec99905_8209_1_2134 e h) (ec99905_8209_1_729 e)

private theorem ec99905_8209_1_2136 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8209_1_1332 e) (ec99905_8209_1_727 e)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_1332 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8209_1_1332 e) (ec99905_8209_1_727 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_727 e) (ec99905_8209_1_1332 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_727 e) (ec99905_8209_1_729 e)) (ec99905_8209_1_2134 e h)

private theorem ec99905_8209_1_2137 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8209_1_1332 e) (ec99905_8209_1_727 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8209_1_1227 e) (ec99905_8209_1_773 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_1227 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_773 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8209_1_1332 e) (ec99905_8209_1_727 e))) ↦ (ec99905_8209_1_1328 e).2.2.2.2.1 (ec99905_8209_1_2136 e h)

private theorem ec99905_8209_1_2138 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8209_1_1332 e) (ec99905_8209_1_727 e)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_1227 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8209_1_1332 e) (ec99905_8209_1_727 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_8209_1_1227 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8209_1_1227 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_8209_1_1332 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8209_1_1227 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_773 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8209_1_1332 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_8209_1_1328 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_773 e) (ec99905_8209_1_776 e).1)) (ec99905_8209_1_2136 e h))

private theorem ec99905_8209_1_2139 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8209_1_1332 e) (ec99905_8209_1_727 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8209_1_1152 e) (ec99905_8209_1_581 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_1152 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_581 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8209_1_1332 e) (ec99905_8209_1_727 e))) ↦ (ec99905_8209_1_1219 e).2.2.2.2.1 (ec99905_8209_1_2138 e h)

private theorem ec99905_8209_1_2140 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8209_1_1332 e) (ec99905_8209_1_727 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8209_1_1016 e) (ec99905_8209_1_639 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_1016 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_639 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8209_1_1332 e) (ec99905_8209_1_727 e))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_8209_1_1016 e) (ec99905_8209_1_639 e)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_8209_1_1152 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8209_1_1152 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_8209_1_1227 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8209_1_1152 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_581 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8209_1_1227 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_8209_1_1219 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_581 e) (ec99905_8209_1_584 e).1)) (ec99905_8209_1_2138 e h)))

private theorem ec99905_8209_1_2141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8209_1_639 e) (ec99905_8209_1_543 e) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_171 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8209_1_639 e) (ec99905_8209_1_543 e)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 28) ec99905_8209_1_54 (ec99905_8209_1_696 e) (Nat.add ec99905_8209_1_286 ec99905_8209_1_412) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_171 e) (nat_lit 0) ec99905_8209_1_110 (ec99905_8209_1_768 e) (ec99905_8209_1_1273 e) (nat_lit 5) ((by decide +kernel)) (ec99905_8209_1_766 e ec99905_8209_1_286 ec99905_8209_1_412 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8209_1_750 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_481 e) (nat_lit 0) ec99905_8209_1_189 (ec99905_8209_1_757 e) (ec99905_8209_1_1160 e) (ec99905_8209_1_108 (ec99905_8209_1_882 e) (Nat.add ec99905_8209_1_290 ec99905_8209_1_416) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_481 e) (nat_lit 0) ec99905_8209_1_129 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_8209_1_931 e)) (ec99905_8209_1_934 e (nat_lit 1) (ec99905_8209_1_481 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_8209_1_1285 e)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8209_1_931 e) ec99905_8209_1_290 ec99905_8209_1_416 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8209_1_931 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_639 e) (nat_lit 0) ec99905_8209_1_180 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8209_1_931 e)) (ec99905_8209_1_932 e ec99905_8209_1_22 (ec99905_8209_1_639 e) (ec99905_8209_1_598 e) (ec99905_8209_1_930 e)) (ec99905_8209_1_1598 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8209_1_931 e) (ec99905_8209_1_639 e) (ec99905_8209_1_543 e) ec99905_8209_1_211 ec99905_8209_1_198 (ec99905_8209_1_934 e ec99905_8209_1_22 (ec99905_8209_1_639 e) (ec99905_8209_1_598 e) (ec99905_8209_1_930 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8209_1_931 e) (ec99905_8209_1_481 e) ec99905_8209_1_137 (nat_lit 2) (ec99905_8209_1_932 e (nat_lit 1) (ec99905_8209_1_481 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_8209_1_1285 e))) h)))) (ec99905_8209_1_1454 e))

private theorem ec99905_8209_1_2142 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8209_1_1332 e) (ec99905_8209_1_727 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8209_1_1332 e) (ec99905_8209_1_727 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec99905_8209_1_639 e) (ec99905_8209_1_543 e) (fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8209_1_639 e) (ec99905_8209_1_543 e)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 495200) ec99905_8209_1_367 (ec99905_8209_1_1267 e) (Nat.add ec99905_8209_1_1260 ec99905_8209_1_1335) (ec99905_8209_1_1650 e ec_h0 (ec99905_8209_1_1317 e ec99905_8209_1_1099 ec99905_8209_1_1127 Bool.false Bool.false (ec99905_8209_1_1317 e ec99905_8209_1_816 ec99905_8209_1_800 Bool.false Bool.false (ec99905_8209_1_1315 e ec99905_8209_1_794 Bool.false (nat_lit 1199) (ec99905_8209_1_1323 e ec99905_8209_1_162 ec99905_8209_1_424 ec99905_8209_1_445 ec99905_8209_1_614 (ec99905_8209_1_1316 e ec99905_8209_1_86 ec99905_8209_1_429 (nat_lit 100) (ec99905_8209_1_1297 e ec99905_8209_1_16 ec99905_8209_1_86 (ec99905_8209_1_619 e) (ec99905_8209_1_1549 e))) (ec99905_8209_1_1289 e ec99905_8209_1_310 ec99905_8209_1_424 (ec99905_8209_1_1207 e) (ec99905_8209_1_1303 e)) ec99905_8209_1_635)) (ec99905_8209_1_1315 e ec99905_8209_1_761 Bool.false (nat_lit 24) (ec99905_8209_1_1323 e (ec99905_8209_1_240 e) (ec99905_8209_1_556 e) ec99905_8209_1_509 ec99905_8209_1_557 (ec99905_8209_1_1316 e (ec99905_8209_1_152 e) ec99905_8209_1_447 (nat_lit 50) (ec99905_8209_1_1297 e ec99905_8209_1_65 (ec99905_8209_1_152 e) (ec99905_8209_1_687 e) (ec99905_8209_1_1523 e))) (ec99905_8209_1_1289 e ec99905_8209_1_204 (ec99905_8209_1_556 e) (ec99905_8209_1_995 e) (ec99905_8209_1_1488 e)) (ec99905_8209_1_403 e)))) (ec99905_8209_1_1317 e ec99905_8209_1_725 ec99905_8209_1_933 Bool.false Bool.false (ec99905_8209_1_1315 e ec99905_8209_1_690 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_8209_1_1287 e) (ec99905_8209_1_563 e) (ec99905_8209_1_233 e) ec99905_8209_1_387 ec99905_8209_1_501 (ec99905_8209_1_1297 e (nat_lit 1) (ec99905_8209_1_563 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 495200)) (ec99905_8209_1_1561 e)) (ec99905_8209_1_1321 e (ec99905_8209_1_152 e) ec99905_8209_1_466 (nat_lit 2) (ec99905_8209_1_1546 e)) (ec99905_8209_1_402 e))) (ec99905_8209_1_1315 e ec99905_8209_1_916 Bool.false (nat_lit 24) (ec99905_8209_1_1312 e (ec99905_8209_1_556 e) (ec99905_8209_1_573 e ec99905_8209_1_513) ec99905_8209_1_569 ec99905_8209_1_719 (ec99905_8209_1_1297 e ec99905_8209_1_204 (ec99905_8209_1_556 e) (ec99905_8209_1_995 e) (ec99905_8209_1_1488 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_8209_1_1287 e) (ec99905_8209_1_563 e) ec99905_8209_1_513 ec99905_8209_1_397 ec99905_8209_1_548 (ec99905_8209_1_1289 e (nat_lit 1) (ec99905_8209_1_563 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 495200)) (ec99905_8209_1_1561 e)) (ec99905_8209_1_1321 e ec99905_8209_1_446 ec99905_8209_1_510 (nat_lit 4) (ec99905_8209_1_1289 e ec99905_8209_1_117 ec99905_8209_1_446 (ec99905_8209_1_827 e) (ec99905_8209_1_1505 e)))) (ec99905_8209_1_605 e (ec99905_8209_1_495 e) (ec99905_8209_1_2133 e ec_h0) (ec99905_8209_1_1768 e (ec99905_8209_1_2132 e ec_h0 (ec99905_8209_1_1577 e ec99905_8209_1_1513 ec99905_8209_1_1520 Bool.true Bool.true (ec99905_8209_1_2125 e (ec99905_8209_1_1577 e ec99905_8209_1_1408 ec99905_8209_1_1447 Bool.true Bool.false (ec99905_8209_1_1577 e ec99905_8209_1_1197 ec99905_8209_1_1347 Bool.true Bool.true (ec99905_8209_1_1570 e ec99905_8209_1_1180 Bool.true (nat_lit 471859199) (ec99905_8209_1_2066 e (ec99905_8209_1_2135 e h))) (ec99905_8209_1_2102 e)) (ec99905_8209_1_1577 e ec99905_8209_1_1346 ec99905_8209_1_1359 Bool.false Bool.false (ec99905_8209_1_1570 e ec99905_8209_1_1344 Bool.false (nat_lit 471859199) (ec99905_8209_1_2098 e (ec99905_8209_1_2137 e h))) (ec99905_8209_1_1570 e ec99905_8209_1_1357 Bool.false (nat_lit 471859199) (ec99905_8209_1_2087 e (ec99905_8209_1_2139 e h)))))) (ec99905_8209_1_1577 e ec99905_8209_1_1465 ec99905_8209_1_1483 Bool.true Bool.true (ec99905_8209_1_1577 e ec99905_8209_1_1386 ec99905_8209_1_1403 Bool.false Bool.true (ec99905_8209_1_1570 e ec99905_8209_1_1384 Bool.false (nat_lit 471859199) (ec99905_8209_1_2050 e (ec99905_8209_1_2140 e h))) (ec99905_8209_1_2109 e ec_h0)) (ec99905_8209_1_1577 e ec99905_8209_1_1444 ec99905_8209_1_1419 Bool.false Bool.true (ec99905_8209_1_1577 e ec99905_8209_1_1274 ec99905_8209_1_1389 Bool.false Bool.false (ec99905_8209_1_1570 e ec99905_8209_1_1269 Bool.false (nat_lit 471859199) (ec99905_8209_1_2108 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_8209_1_481 e) (ec99905_8209_1_171 e) Bool.false (nat_lit 6) (nat_lit 1) (ec99905_8209_1_572 e) ((by decide +kernel))).1 (ec99905_8209_1_2141 e h_1)))) (ec99905_8209_1_2106 e ec_h0)) (ec99905_8209_1_1577 e ec99905_8209_1_1340 ec99905_8209_1_1271 Bool.true Bool.true (ec99905_8209_1_1570 e ec99905_8209_1_1337 Bool.true (nat_lit 471859199) (ec99905_8209_1_2099 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec99905_8209_1_639 e) (ec99905_8209_1_481 e) (ec99905_8209_1_1598 e) (ec99905_8209_1_1216 e (Nat.add ec99905_8209_1_1141 ec99905_8209_1_1145) (ec99905_8209_1_639 e) (ec99905_8209_1_543 e) ec99905_8209_1_570 ec99905_8209_1_547 (ec99905_8209_1_1440 e) (ec99905_8209_1_1484 e) (nat_lit 0) ((by decide +kernel)) (ec99905_8209_1_1225 e ec99905_8209_1_1141 ec99905_8209_1_1145 Bool.true Bool.false (ec99905_8209_1_1225 e ec99905_8209_1_685 ec99905_8209_1_979 Bool.false Bool.true (ec99905_8209_1_1223 e ec99905_8209_1_668 Bool.false (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8209_1_1217 e) ec99905_8209_1_86 (ec99905_8209_1_171 e) ec99905_8209_1_349 ec99905_8209_1_473 (ec99905_8209_1_1516 e) (ec99905_8209_1_1485 e) (ec99905_8209_1_101 e (ec99905_8209_1_2141 e h_1)))) (ec99905_8209_1_1254 e ec99905_8209_1_872 Bool.true Bool.false (ec99905_8209_1_1556 e) (ec99905_8209_1_1595 e))) (ec99905_8209_1_1225 e ec99905_8209_1_695 ec99905_8209_1_986 Bool.false Bool.false (ec99905_8209_1_1583 e) (ec99905_8209_1_1277 e ec99905_8209_1_740 Bool.false Bool.false (ec99905_8209_1_1592 e) (ec99905_8209_1_1578 e)))))))) (ec99905_8209_1_2061 e ec_h0))))))))))))) ((by decide +kernel))) fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec99905_8209_1_543 e) (ec99905_8209_1_639 e)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1980400) ec99905_8209_1_363 (ec99905_8209_1_1268 e) (Nat.add ec99905_8209_1_1264 ec99905_8209_1_1336) (ec99905_8209_1_1654 e ec_h0 (ec99905_8209_1_1313 e ec99905_8209_1_1101 ec99905_8209_1_1131 Bool.false Bool.false (ec99905_8209_1_1313 e ec99905_8209_1_814 ec99905_8209_1_804 Bool.false Bool.false (ec99905_8209_1_1310 e ec99905_8209_1_793 Bool.false (nat_lit 4799) (ec99905_8209_1_1318 e ec99905_8209_1_162 ec99905_8209_1_424 ec99905_8209_1_465 ec99905_8209_1_601 (ec99905_8209_1_1309 e ec99905_8209_1_86 ec99905_8209_1_435 (nat_lit 100) (ec99905_8209_1_1295 e ec99905_8209_1_41 ec99905_8209_1_86 (ec99905_8209_1_617 e) (ec99905_8209_1_1547 e))) (ec99905_8209_1_1299 e ec99905_8209_1_322 ec99905_8209_1_424 (ec99905_8209_1_1209 e) (ec99905_8209_1_1296 e)) ec99905_8209_1_635)) (ec99905_8209_1_1310 e ec99905_8209_1_763 Bool.false (nat_lit 99) (ec99905_8209_1_1318 e (ec99905_8209_1_240 e) (ec99905_8209_1_556 e) ec99905_8209_1_507 ec99905_8209_1_539 (ec99905_8209_1_1309 e (ec99905_8209_1_152 e) ec99905_8209_1_453 (nat_lit 50) (ec99905_8209_1_1295 e ec99905_8209_1_75 (ec99905_8209_1_152 e) (ec99905_8209_1_699 e) (ec99905_8209_1_1522 e))) (ec99905_8209_1_1299 e ec99905_8209_1_226 (ec99905_8209_1_556 e) (ec99905_8209_1_990 e) (ec99905_8209_1_1489 e)) (ec99905_8209_1_403 e)))) (ec99905_8209_1_1313 e ec99905_8209_1_724 ec99905_8209_1_929 Bool.false Bool.false (ec99905_8209_1_1310 e ec99905_8209_1_698 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_8209_1_1301 e) (ec99905_8209_1_563 e) (ec99905_8209_1_233 e) ec99905_8209_1_381 ec99905_8209_1_485 (ec99905_8209_1_1295 e (nat_lit 1) (ec99905_8209_1_563 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1980400)) (ec99905_8209_1_1560 e)) (ec99905_8209_1_1306 e (ec99905_8209_1_152 e) ec99905_8209_1_474 (nat_lit 2) (ec99905_8209_1_1548 e)) (ec99905_8209_1_402 e))) (ec99905_8209_1_1310 e ec99905_8209_1_911 Bool.false (nat_lit 99) (ec99905_8209_1_1314 e (ec99905_8209_1_556 e) (ec99905_8209_1_573 e ec99905_8209_1_487) ec99905_8209_1_538 ec99905_8209_1_718 (ec99905_8209_1_1295 e ec99905_8209_1_226 (ec99905_8209_1_556 e) (ec99905_8209_1_990 e) (ec99905_8209_1_1489 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_8209_1_1301 e) (ec99905_8209_1_563 e) ec99905_8209_1_487 ec99905_8209_1_393 ec99905_8209_1_540 (ec99905_8209_1_1299 e (nat_lit 1) (ec99905_8209_1_563 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1980400)) (ec99905_8209_1_1560 e)) (ec99905_8209_1_1306 e ec99905_8209_1_446 ec99905_8209_1_492 (nat_lit 3) (ec99905_8209_1_1299 e ec99905_8209_1_141 ec99905_8209_1_446 (ec99905_8209_1_826 e) (ec99905_8209_1_1506 e)))) (ec99905_8209_1_616 e (ec99905_8209_1_495 e) (ec99905_8209_1_2133 e ec_h0) (ec99905_8209_1_1977 e (ec99905_8209_1_2128 e (ec99905_8209_1_1540 e ec99905_8209_1_1495 ec99905_8209_1_1496 Bool.true Bool.true (ec99905_8209_1_1540 e ec99905_8209_1_1414 ec99905_8209_1_1470 Bool.true Bool.false (ec99905_8209_1_2013 e (ec99905_8209_1_1933 e (ec99905_8209_1_1539 e ec99905_8209_1_1163 Bool.true (nat_lit 39) (ec99905_8209_1_1950 e (ec99905_8209_1_2135 e h))))) (ec99905_8209_1_1540 e ec99905_8209_1_1345 ec99905_8209_1_1438 Bool.false Bool.false (ec99905_8209_1_1539 e ec99905_8209_1_1342 Bool.false (nat_lit 39) (ec99905_8209_1_1998 e (ec99905_8209_1_2137 e h))) (ec99905_8209_1_2049 e (ec99905_8209_1_1539 e ec99905_8209_1_1352 Bool.false (nat_lit 39) (ec99905_8209_1_1919 e (ec99905_8209_1_2139 e h)))))) (ec99905_8209_1_1540 e ec99905_8209_1_1462 ec99905_8209_1_1451 Bool.true Bool.true (ec99905_8209_1_1540 e ec99905_8209_1_1378 ec99905_8209_1_1396 Bool.false Bool.true (ec99905_8209_1_1539 e ec99905_8209_1_1364 Bool.false (nat_lit 39) (ec99905_8209_1_1775 e (ec99905_8209_1_2140 e h))) (ec99905_8209_1_2113 e ec_h0)) (ec99905_8209_1_2016 e ec_h0 (ec99905_8209_1_2055 e ec_h0 (ec99905_8209_1_1539 e ec99905_8209_1_1283 Bool.false (nat_lit 39) (ec99905_8209_1_2045 e (ec99905_8209_1_85 (nat_lit 2) (ec99905_8209_1_639 e) ec99905_8209_1_86 (ec99905_8209_1_1598 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 28) ec99905_8209_1_186 (ec99905_8209_1_1025 e) (Nat.add ec99905_8209_1_365 ec99905_8209_1_951) (ec99905_8209_1_639 e) ec99905_8209_1_156 (ec99905_8209_1_234 ec99905_8209_1_136) (Nat.mul (nat_lit 4) ec99905_8209_1_279) (ec99905_8209_1_1080 e ec99905_8209_1_136 (ec99905_8209_1_639 e) (ec99905_8209_1_780 e) (ec99905_8209_1_1078 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8209_1_1084 e) ec99905_8209_1_86 ec99905_8209_1_279 (nat_lit 4) (ec99905_8209_1_1085 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec99905_8209_1_1457 e))) (nat_lit 0) ((by decide +kernel)) Bool.false (ec99905_8209_1_1090 e ec99905_8209_1_365 ec99905_8209_1_951 Bool.false Bool.false (ec99905_8209_1_1089 e (ec99905_8209_1_442 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_306 (nat_lit 0) (ec99905_8209_1_1085 e ec99905_8209_1_18 (ec99905_8209_1_442 e) ec99905_8209_1_289 (ec99905_8209_1_1436 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_8209_1_1084 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (ec99905_8209_1_442 e) (ec99905_8209_1_481 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec99905_8209_1_442 e) (ec99905_8209_1_481 e) (ec99905_8209_1_283 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 28) ec99905_8209_1_54 (ec99905_8209_1_696 e) (Nat.add ec99905_8209_1_301 ec99905_8209_1_412) (ec99905_8209_1_481 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_189 (nat_lit 0) (ec99905_8209_1_1160 e) (ec99905_8209_1_757 e) (nat_lit 0) ((by decide +kernel)) Bool.false (ec99905_8209_1_766 e ec99905_8209_1_301 ec99905_8209_1_412 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8209_1_750 e) ec99905_8209_1_187 Bool.false (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8209_1_750 e) (ec99905_8209_1_171 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_110 (nat_lit 0) (ec99905_8209_1_1273 e) (ec99905_8209_1_768 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_171 e) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_171 e)) ec99905_8209_1_86 (ec99905_8209_1_171 e) (ec99905_8209_1_101 e) (ec99905_8209_1_1216 e (Nat.add ec99905_8209_1_1142 ec99905_8209_1_1162) (ec99905_8209_1_171 e) ec99905_8209_1_86 ec99905_8209_1_473 ec99905_8209_1_349 (ec99905_8209_1_1485 e) (ec99905_8209_1_1516 e) (nat_lit 5) ((by decide +kernel)) (ec99905_8209_1_1225 e ec99905_8209_1_1142 ec99905_8209_1_1162 Bool.true Bool.true (ec99905_8209_1_1254 e ec99905_8209_1_1092 Bool.true Bool.false (ec99905_8209_1_1556 e) (ec99905_8209_1_1225 e ec99905_8209_1_872 ec99905_8209_1_695 Bool.false Bool.false (ec99905_8209_1_1595 e) (ec99905_8209_1_1583 e))) (ec99905_8209_1_1277 e ec99905_8209_1_1070 Bool.false Bool.true (ec99905_8209_1_1592 e) (ec99905_8209_1_1225 e ec99905_8209_1_740 ec99905_8209_1_783 Bool.false Bool.true (ec99905_8209_1_1578 e) (ec99905_8209_1_1226 e (ec99905_8209_1_543 e) (ec99905_8209_1_639 e) ec99905_8209_1_547 ec99905_8209_1_570 (ec99905_8209_1_1484 e) (ec99905_8209_1_1440 e) h_1))))))))) (ec99905_8209_1_1454 e))))) (ec99905_8209_1_1090 e ec99905_8209_1_610 ec99905_8209_1_745 Bool.false Bool.false (ec99905_8209_1_1089 e ec99905_8209_1_145 ec99905_8209_1_156 ec99905_8209_1_366 ec99905_8209_1_313 (ec99905_8209_1_1085 e ec99905_8209_1_54 ec99905_8209_1_145 (ec99905_8209_1_663 e) (ec99905_8209_1_1390 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8209_1_1084 e) ec99905_8209_1_86 ec99905_8209_1_247 (nat_lit 4) (ec99905_8209_1_1080 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec99905_8209_1_1457 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec99905_8209_1_145 ec99905_8209_1_156 ec99905_8209_1_532)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_8209_1_1084 e) (ec99905_8209_1_639 e) (ec99905_8209_1_603 e) ec99905_8209_1_395 ec99905_8209_1_600 (ec99905_8209_1_1085 e ec99905_8209_1_136 (ec99905_8209_1_639 e) (ec99905_8209_1_780 e) (ec99905_8209_1_1078 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_8209_1_1084 e) (ec99905_8209_1_442 e) ec99905_8209_1_145 ec99905_8209_1_316 ec99905_8209_1_357 (ec99905_8209_1_1080 e ec99905_8209_1_18 (ec99905_8209_1_442 e) ec99905_8209_1_289 (ec99905_8209_1_1436 e)) (ec99905_8209_1_1080 e ec99905_8209_1_54 ec99905_8209_1_145 (ec99905_8209_1_663 e) (ec99905_8209_1_1390 e))) (ec99905_8209_1_490 e)))))))))))))))))))) ((by decide +kernel))

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

private theorem ec99905_10578_1_3 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_10578_1_18 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10578_1_3 e ec_h0).2

private theorem ec99905_10578_1_25 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10578_1_18 e ec_h0).2.2

private theorem ec99905_10578_1_182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec99905_10578_1_34) (@Nat.cast Real Real.instNatCast (ec99905_10578_1_31 e))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec99905_10578_1_34) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (ec99905_10578_1_31 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_10578_1_34 (ec99905_10578_1_31 e) (ec99905_10578_1_25 e ec_h0).1

private theorem ec99905_10578_1_244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec99905_10578_1_89 (ec99905_10578_1_70 e)) (ec99905_10578_1_70 e) Bool.false (nat_lit 6) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_10578_1_89 (ec99905_10578_1_70 e) Bool.false (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_10578_1_36)

private theorem ec99905_10578_1_269 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10578_1_71 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_10578_1_71 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_10578_1_71 ec99905_10578_1_50 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_10578_1_34))

private theorem ec99905_10578_1_376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10578_1_70 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10578_1_71 (ec99905_10578_1_70 e) ec99905_10578_1_269 (ec99905_10578_1_182 e ec_h0).1

private theorem ec99905_10578_1_562 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)

private theorem ec99905_10578_1_563 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)

private theorem ec99905_10578_1_564 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_316 (ec99905_10578_1_560 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)

private theorem ec99905_10578_1_565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181337028267787005633177600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181337028267787005633177600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181337028267787005633177600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10578_1_316 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)

private theorem ec99905_10578_1_568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_10578_1_561 e)

private theorem ec99905_10578_1_569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_10578_1_561 e)

private theorem ec99905_10578_1_572 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_10578_1_561 e)

private theorem ec99905_10578_1_574 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_10578_1_561 e)

private theorem ec99905_10578_1_575 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (ec99905_10578_1_123 e) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_123 e) y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_574 e (ec99905_10578_1_123 e)

private theorem ec99905_10578_1_582 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_305 (ec99905_10578_1_559 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_305 (ec99905_10578_1_239 e) (ec99905_10578_1_559 e) (ec99905_10578_1_564 e)

private theorem ec99905_10578_1_583 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_302 (ec99905_10578_1_557 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_302 (ec99905_10578_1_237 e) (ec99905_10578_1_557 e) (ec99905_10578_1_582 e)

private theorem ec99905_10578_1_584 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_294 (ec99905_10578_1_555 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_294 (ec99905_10578_1_210 e) (ec99905_10578_1_555 e) (ec99905_10578_1_583 e)

private theorem ec99905_10578_1_586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_293 (ec99905_10578_1_553 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_293 (ec99905_10578_1_266 e) (ec99905_10578_1_553 e) (ec99905_10578_1_584 e)

private theorem ec99905_10578_1_594 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_291 (ec99905_10578_1_552 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_291 (ec99905_10578_1_274 e) (ec99905_10578_1_552 e) (ec99905_10578_1_586 e)

private theorem ec99905_10578_1_602 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_285 (ec99905_10578_1_551 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_285 (ec99905_10578_1_377 e) (ec99905_10578_1_551 e) (ec99905_10578_1_594 e)

private theorem ec99905_10578_1_608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_278 (ec99905_10578_1_547 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_278 (ec99905_10578_1_384 e) (ec99905_10578_1_547 e) (ec99905_10578_1_602 e)

private theorem ec99905_10578_1_611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_271 (ec99905_10578_1_544 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_271 (ec99905_10578_1_224 e) (ec99905_10578_1_544 e) (ec99905_10578_1_608 e)

private theorem ec99905_10578_1_616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_262 (ec99905_10578_1_541 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_262 ec99905_10578_1_23 (ec99905_10578_1_541 e) (ec99905_10578_1_611 e)

private theorem ec99905_10578_1_622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_253 (ec99905_10578_1_538 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_253 (ec99905_10578_1_90 e) (ec99905_10578_1_538 e) (ec99905_10578_1_616 e)

private theorem ec99905_10578_1_628 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_251 (ec99905_10578_1_536 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_251 ec99905_10578_1_21 (ec99905_10578_1_536 e) (ec99905_10578_1_622 e)

private theorem ec99905_10578_1_632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_240 (ec99905_10578_1_533 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_240 ec99905_10578_1_19 (ec99905_10578_1_533 e) (ec99905_10578_1_628 e)

private theorem ec99905_10578_1_639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_213 (ec99905_10578_1_528 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_213 ec99905_10578_1_20 (ec99905_10578_1_528 e) (ec99905_10578_1_632 e)

private theorem ec99905_10578_1_646 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_208 (ec99905_10578_1_526 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_208 (ec99905_10578_1_75 e) (ec99905_10578_1_526 e) (ec99905_10578_1_639 e)

private theorem ec99905_10578_1_650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_200 (ec99905_10578_1_522 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_200 (ec99905_10578_1_241 e) (ec99905_10578_1_522 e) (ec99905_10578_1_646 e)

private theorem ec99905_10578_1_654 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) (ec99905_10578_1_123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 ec99905_10578_1_192) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_562 e ec99905_10578_1_192 (ec99905_10578_1_123 e) (ec99905_10578_1_516 e) (ec99905_10578_1_650 e)

private theorem ec99905_10578_1_655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_192 (ec99905_10578_1_516 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_192 (ec99905_10578_1_123 e) (ec99905_10578_1_516 e) (ec99905_10578_1_650 e)

private theorem ec99905_10578_1_659 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) ec99905_10578_1_22 ec99905_10578_1_343 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_123 e) ec99905_10578_1_22) (Nat.add ec99905_10578_1_375 ec99905_10578_1_343) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_575 e ec99905_10578_1_22 ec99905_10578_1_375 ec99905_10578_1_343 (ec99905_10578_1_654 e)

private theorem ec99905_10578_1_664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_179 (ec99905_10578_1_496 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_179 (ec99905_10578_1_290 e) (ec99905_10578_1_496 e) (ec99905_10578_1_655 e)

private theorem ec99905_10578_1_668 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_162 (ec99905_10578_1_479 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_162 (ec99905_10578_1_238 e) (ec99905_10578_1_479 e) (ec99905_10578_1_664 e)

private theorem ec99905_10578_1_671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_135 (ec99905_10578_1_446 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_135 (ec99905_10578_1_287 e) (ec99905_10578_1_446 e) (ec99905_10578_1_668 e)

private theorem ec99905_10578_1_676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e) ec99905_10578_1_101 (ec99905_10578_1_427 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_563 e ec99905_10578_1_101 ec99905_10578_1_24 (ec99905_10578_1_427 e) (ec99905_10578_1_671 e)

private theorem ec99905_10578_1_683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181337028267787005633177600) ec99905_10578_1_316 (ec99905_10578_1_560 e)) ec99905_10578_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10578_1_316 ec99905_10578_1_57) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_562 e ec99905_10578_1_57 ec99905_10578_1_22 (ec99905_10578_1_397 e) (ec99905_10578_1_676 e)

private theorem ec99905_10578_1_743 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10578_1_561 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10578_1_123 e) ec99905_10578_1_22) (Nat.add ec99905_10578_1_375 ec99905_10578_1_343) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_659 e (ec99905_10578_1_683 e)

private theorem ec99905_10578_1_750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10578_1_239 e) (ec99905_10578_1_149 e ec99905_10578_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_439 ec99905_10578_1_455) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10578_1_568 e (ec99905_10578_1_239 e) (ec99905_10578_1_149 e ec99905_10578_1_22) ec99905_10578_1_439 ec99905_10578_1_455 (ec99905_10578_1_565 e ec99905_10578_1_305 (ec99905_10578_1_239 e) (ec99905_10578_1_559 e) (ec99905_10578_1_564 e)) (ec99905_10578_1_743 e)

private theorem ec99905_10578_1_751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_439 ec99905_10578_1_455) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_750 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_10578_1_212 e) (ec99905_10578_1_70 e) Bool.false (nat_lit 6) (nat_lit 1) (ec99905_10578_1_244 e) ((by decide +kernel))).1 (ec99905_10578_1_376 e ec_h0))

private theorem ec99905_10578_1_755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.mul (Nat.succ (nat_lit 2457599)) ec99905_10578_1_503) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_569 e ec99905_10578_1_503 Bool.false (nat_lit 2457599) (ec99905_10578_1_751 e ec_h0)

private theorem ec99905_10578_1_757_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) ec99905_10578_1_477 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10578_1_561 e) (Nat.add ec99905_10578_1_504 ec99905_10578_1_477) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10578_1_572 e ec99905_10578_1_504 ec99905_10578_1_477 Bool.false Bool.true (ec99905_10578_1_755 e ec_h0)

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10578_1_757_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10578_1_757_oai
