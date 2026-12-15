-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.shift_le
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:44:42.803086+00:00
-- url     : https://prove2.me/submissions/cf94a0d9-0017-4792-a95b-6bcfd17ffbbe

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
import Definitions.hex_f2.hex_69.Def_OAIQ840LP008
import Definitions.hex_9b.hex_0b.Def_OAIQ840LP009
import Theorems.hex_60.hex_8b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLe
import Theorems.hex_42.hex_fc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt
import Theorems.hex_37.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe
import Theorems.hex_70.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist
import Theorems.hex_95.hex_f0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join
import Theorems.hex_bc.hex_78.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left
import Theorems.hex_92.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge
import Theorems.hex_67.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right
import Theorems.hex_64.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_single
import Theorems.hex_7c.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeL
import Theorems.hex_d3.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeR
import Theorems.hex_46.hex_87.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM
import Theorems.hex_92.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP
import Theorems.hex_4b.hex_2d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM
import Theorems.hex_de.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP
import Theorems.hex_d5.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE
import Theorems.hex_c7.hex_a6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT
import Theorems.hex_7b.hex_0a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish
import Theorems.hex_a6.hex_ca.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full
import Theorems.hex_33.hex_46.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul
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
import Theorems.hex_39.hex_b6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken
import Theorems.hex_aa.hex_6f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2
import Theorems.hex_94.hex_cc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower
import Theorems.hex_98.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct
import Theorems.hex_fc.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose
import Theorems.hex_dd.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left
import Theorems.hex_72.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_a2.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear
import Theorems.hex_ce.hex_47.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule
import Theorems.hex_c8.hex_89.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq
import Theorems.hex_1b.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_10.hex_80.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule
import Theorems.hex_21.hex_b4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules
import Theorems.hex_73.hex_f9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_36.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_mul
import Theorems.hex_29.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules
import Theorems.hex_f9.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_43.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven
import Theorems.hex_83.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_28.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS
import Theorems.hex_7d.hex_26.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_e4.hex_c8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe
import Theorems.hex_d1.hex_c7.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_bScale

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

private theorem ec99905_2545_1_8 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_2545_1_10 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2545_1_8 e ec_h0).2

private theorem ec99905_2545_1_15 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2545_1_10 e ec_h0).2.2

private theorem ec99905_2545_1_101 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec99905_2545_1_38 (ec99905_2545_1_46 e)) (ec99905_2545_1_46 e) Bool.false (nat_lit 200) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_2545_1_38 (ec99905_2545_1_46 e) Bool.false (nat_lit 200) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_2545_1_19)

private theorem ec99905_2545_1_183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2545_1_46 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2545_1_42 (ec99905_2545_1_46 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_2545_1_42 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_2545_1_42 ec99905_2545_1_26 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_2545_1_20))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_2545_1_20 (ec99905_2545_1_17 e) (ec99905_2545_1_15 e ec_h0).1).1

private theorem ec99905_2545_1_280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)

private theorem ec99905_2545_1_281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_124 (ec99905_2545_1_278 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)

private theorem ec99905_2545_1_282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)

private theorem ec99905_2545_1_283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)

private theorem ec99905_2545_1_288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2545_1_279 e)

private theorem ec99905_2545_1_291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_2545_1_279 e)

private theorem ec99905_2545_1_292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_2545_1_279 e)

private theorem ec99905_2545_1_298 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_118 (ec99905_2545_1_276 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_118 (ec99905_2545_1_126 e) (ec99905_2545_1_276 e) (ec99905_2545_1_281 e)

private theorem ec99905_2545_1_299 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_115 (ec99905_2545_1_275 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_115 (ec99905_2545_1_117 e) (ec99905_2545_1_275 e) (ec99905_2545_1_298 e)

private theorem ec99905_2545_1_300 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_110 (ec99905_2545_1_274 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_110 (ec99905_2545_1_45 e) (ec99905_2545_1_274 e) (ec99905_2545_1_299 e)

private theorem ec99905_2545_1_302 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_106 (ec99905_2545_1_272 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_106 (ec99905_2545_1_44 e) (ec99905_2545_1_272 e) (ec99905_2545_1_300 e)

private theorem ec99905_2545_1_303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_104 (ec99905_2545_1_266 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_104 (ec99905_2545_1_98 e) (ec99905_2545_1_266 e) (ec99905_2545_1_302 e)

private theorem ec99905_2545_1_304 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_99 (ec99905_2545_1_264 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_99 (ec99905_2545_1_128 e) (ec99905_2545_1_264 e) (ec99905_2545_1_303 e)

private theorem ec99905_2545_1_305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_95 (ec99905_2545_1_263 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_95 ec99905_2545_1_80 (ec99905_2545_1_263 e) (ec99905_2545_1_304 e)

private theorem ec99905_2545_1_310 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_89 (ec99905_2545_1_257 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_89 ec99905_2545_1_92 (ec99905_2545_1_257 e) (ec99905_2545_1_305 e)

private theorem ec99905_2545_1_312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_78 (ec99905_2545_1_254 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_78 (ec99905_2545_1_112 e) (ec99905_2545_1_254 e) (ec99905_2545_1_310 e)

private theorem ec99905_2545_1_317 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_75 (ec99905_2545_1_243 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_75 (ec99905_2545_1_142 e) (ec99905_2545_1_243 e) (ec99905_2545_1_312 e)

private theorem ec99905_2545_1_320 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) ec99905_2545_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_72) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_72 ec99905_2545_1_13 (ec99905_2545_1_237 e) (ec99905_2545_1_317 e)

private theorem ec99905_2545_1_321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_72 (ec99905_2545_1_237 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_72 ec99905_2545_1_13 (ec99905_2545_1_237 e) (ec99905_2545_1_317 e)

private theorem ec99905_2545_1_327 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_2545_1_13) (Nat.mul (nat_lit 2) ec99905_2545_1_163) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_288 e ec99905_2545_1_13 ec99905_2545_1_163 (nat_lit 2) (ec99905_2545_1_320 e)

private theorem ec99905_2545_1_329 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_70 (ec99905_2545_1_224 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_70 ec99905_2545_1_11 (ec99905_2545_1_224 e) (ec99905_2545_1_321 e)

private theorem ec99905_2545_1_330 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) ec99905_2545_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_70 ec99905_2545_1_11 (ec99905_2545_1_224 e) (ec99905_2545_1_321 e)

private theorem ec99905_2545_1_331 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2545_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 ec99905_2545_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_280 e ec99905_2545_1_70 ec99905_2545_1_11 (ec99905_2545_1_224 e) (ec99905_2545_1_321 e)

private theorem ec99905_2545_1_334 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_2545_1_13) ec99905_2545_1_168 → @Eq Real ec99905_2545_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_2545_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_160 ec99905_2545_1_168) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_291 e ec99905_2545_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_2545_1_13) ec99905_2545_1_160 ec99905_2545_1_168 (ec99905_2545_1_331 e)

private theorem ec99905_2545_1_335 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) ec99905_2545_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_59) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_59 ec99905_2545_1_12 (ec99905_2545_1_199 e) (ec99905_2545_1_329 e)

private theorem ec99905_2545_1_337 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_59 (ec99905_2545_1_199 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_59 ec99905_2545_1_12 (ec99905_2545_1_199 e) (ec99905_2545_1_329 e)

private theorem ec99905_2545_1_339 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec99905_2545_1_12) (Nat.mul (nat_lit 3) ec99905_2545_1_159) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_288 e ec99905_2545_1_12 ec99905_2545_1_159 (nat_lit 3) (ec99905_2545_1_335 e)

private theorem ec99905_2545_1_340 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_50 (ec99905_2545_1_191 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_50 ec99905_2545_1_14 (ec99905_2545_1_191 e) (ec99905_2545_1_337 e)

private theorem ec99905_2545_1_341 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) ec99905_2545_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_50 ec99905_2545_1_14 (ec99905_2545_1_191 e) (ec99905_2545_1_337 e)

private theorem ec99905_2545_1_342 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2545_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 ec99905_2545_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_280 e ec99905_2545_1_50 ec99905_2545_1_14 (ec99905_2545_1_191 e) (ec99905_2545_1_337 e)

private theorem ec99905_2545_1_348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) ec99905_2545_1_11 ec99905_2545_1_161 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) (Nat.add ec99905_2545_1_162 ec99905_2545_1_161) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_292 e ec99905_2545_1_27 ec99905_2545_1_11 ec99905_2545_1_162 ec99905_2545_1_161 (ec99905_2545_1_339 e)

private theorem ec99905_2545_1_350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_37 (ec99905_2545_1_171 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_37 ec99905_2545_1_87 (ec99905_2545_1_171 e) (ec99905_2545_1_340 e)

private theorem ec99905_2545_1_352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) ec99905_2545_1_200 → @Eq Real ec99905_2545_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_149 ec99905_2545_1_200) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_291 e ec99905_2545_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) ec99905_2545_1_149 ec99905_2545_1_200 (ec99905_2545_1_342 e)

private theorem ec99905_2545_1_355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (ec99905_2545_1_55 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_18 (ec99905_2545_1_55 e) (ec99905_2545_1_131 e) (ec99905_2545_1_350 e)

private theorem ec99905_2545_1_356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_18 (ec99905_2545_1_131 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_18 (ec99905_2545_1_55 e) (ec99905_2545_1_131 e) (ec99905_2545_1_350 e)

private theorem ec99905_2545_1_362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_7 (ec99905_2545_1_108 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_7 ec99905_2545_1_26 (ec99905_2545_1_108 e) (ec99905_2545_1_356 e)

private theorem ec99905_2545_1_365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) ec99905_2545_1_14 ec99905_2545_1_151 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) (Nat.add ec99905_2545_1_139 ec99905_2545_1_151) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_292 e (ec99905_2545_1_55 e) ec99905_2545_1_14 ec99905_2545_1_139 ec99905_2545_1_151 (ec99905_2545_1_355 e)

private theorem ec99905_2545_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2545_1_100 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_280 e (nat_lit 1) (ec99905_2545_1_100 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6586800)) (ec99905_2545_1_362 e)

private theorem ec99905_2545_1_375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) ec99905_2545_1_193 → @Eq Real (ec99905_2545_1_100 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_130 ec99905_2545_1_193) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_291 e (ec99905_2545_1_100 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) ec99905_2545_1_130 ec99905_2545_1_193 (ec99905_2545_1_369 e)

private theorem ec99905_2545_1_391 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_2545_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_2545_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_160 ec99905_2545_1_168) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_334 e (ec99905_2545_1_327 e)

private theorem ec99905_2545_1_392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_160 ec99905_2545_1_168) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_391 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) ((by decide +kernel)))

private theorem ec99905_2545_1_399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) (Nat.add ec99905_2545_1_162 ec99905_2545_1_161) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_348 e (ec99905_2545_1_330 e)

private theorem ec99905_2545_1_409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) (Nat.add ec99905_2545_1_139 ec99905_2545_1_151) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_365 e (ec99905_2545_1_341 e)

private theorem ec99905_2545_1_421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_2545_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_149 ec99905_2545_1_200) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_352 e (ec99905_2545_1_399 e)

private theorem ec99905_2545_1_422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_149 ec99905_2545_1_200) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_421 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 200) (nat_lit 3) (nat_lit 2) (nat_lit 25) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec99905_2545_1_426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2545_1_100 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_130 ec99905_2545_1_193) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_375 e (ec99905_2545_1_409 e)

private theorem ec99905_2545_1_427 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_130 ec99905_2545_1_193) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_426 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_2545_1_93 e) (ec99905_2545_1_46 e) Bool.false (nat_lit 200) (nat_lit 1) (ec99905_2545_1_101 e) ((by decide +kernel))).1 (ec99905_2545_1_183 e ec_h0))

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

private theorem ec99905_9176_1_9 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_9176_1_20 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9176_1_9 e ec_h0).1

private theorem ec99905_9176_1_21 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9176_1_9 e ec_h0).2

private theorem ec99905_9176_1_25 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9176_1_21 e ec_h0).2

private theorem ec99905_9176_1_27 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9176_1_21 e ec_h0).1

private theorem ec99905_9176_1_28 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9176_1_25 e ec_h0).2

private theorem ec99905_9176_1_29 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9176_1_25 e ec_h0).1

private theorem ec99905_9176_1_42 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec99905_9176_1_60 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9176_1_53 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_53 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_9176_1_53 e)

private theorem ec99905_9176_1_89 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_53 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9176_1_53 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_53 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9176_1_53 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9176_1_53 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_53 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_53 e) → @LE.le Real Real.instLE (ec99905_9176_1_53 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9176_1_53 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_9176_1_53 e)

private theorem ec99905_9176_1_104 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec99905_9176_1_80 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec99905_9176_1_80 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec99905_9176_1_80

private theorem ec99905_9176_1_111 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_9176_1_86 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_9176_1_86 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec99905_9176_1_86

private theorem ec99905_9176_1_196 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_53 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9176_1_53 e) ec99905_9176_1_39)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_53 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9176_1_53 e) ec99905_9176_1_39)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9176_1_53 e) ec99905_9176_1_39)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_9176_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_53 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_53 e) → @LE.le Real Real.instLE (ec99905_9176_1_53 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9176_1_53 e) ec99905_9176_1_39) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_89 e ec99905_9176_1_39 ((by decide +kernel))

private theorem ec99905_9176_1_197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9176_1_2 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9176_1_52 (ec99905_9176_1_2 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec99905_9176_1_29 e ec_h0)

private theorem ec99905_9176_1_198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_50 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9176_1_50 e) ec99905_9176_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9176_1_50 e) ec99905_9176_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_9176_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_50 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_50 e) → @LE.le Real Real.instLE (ec99905_9176_1_50 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9176_1_50 e) ec99905_9176_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_9176_1_50 e) ec99905_9176_1_30 ((by decide +kernel))).2

private theorem ec99905_9176_1_199 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_53 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9176_1_53 e) ec99905_9176_1_39)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9176_1_53 e) ec99905_9176_1_39)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_9176_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_53 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_53 e) → @LE.le Real Real.instLE (ec99905_9176_1_53 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9176_1_53 e) ec99905_9176_1_39) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9176_1_196 e).2

private theorem ec99905_9176_1_200 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_53 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9176_1_53 e) ec99905_9176_1_43)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9176_1_53 e) ec99905_9176_1_43)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_9176_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_53 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_53 e) → @LE.le Real Real.instLE (ec99905_9176_1_53 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9176_1_53 e) ec99905_9176_1_43) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9176_1_89 e ec99905_9176_1_43 ((by decide +kernel))).2

private theorem ec99905_9176_1_209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9176_1_53 e) ec99905_9176_1_39)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_9176_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_53 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9176_1_199 e).2.1

private theorem ec99905_9176_1_210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9176_1_50 e) ec99905_9176_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_9176_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_50 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9176_1_198 e).2.1

private theorem ec99905_9176_1_218 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_9176_1_214)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_9176_1_214)) ec99905_9176_1_214) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec99905_9176_1_214

private theorem ec99905_9176_1_221 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_9176_1_214) :=
  ec99905_9176_1_218.1

private theorem ec99905_9176_1_223 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9176_1_220 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_220 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_9176_1_220 e)

private theorem ec99905_9176_1_225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9176_1_2 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9176_1_2 e) (ec99905_9176_1_197 e ec_h0)

private theorem ec99905_9176_1_239 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_9176_1_236 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_9176_1_236 e))) (ec99905_9176_1_236 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_9176_1_236 e)

private theorem ec99905_9176_1_242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_9176_1_236 e))) (ec99905_9176_1_236 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9176_1_239 e).2

private theorem ec99905_9176_1_243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_9176_1_236 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9176_1_239 e).1

private theorem ec99905_9176_1_255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec99905_9176_1_95 (ec99905_9176_1_96 e)) (ec99905_9176_1_96 e) Bool.false (nat_lit 200) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_9176_1_95 (ec99905_9176_1_96 e) Bool.false (nat_lit 200) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_9176_1_33)

private theorem ec99905_9176_1_268 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_229 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_2 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_229 e) → @LT.lt Real Real.instLT (ec99905_9176_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9176_1_229 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_2 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9176_1_229 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_9176_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_229 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_2 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_229 e) → @LE.le Real Real.instLE (ec99905_9176_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9176_1_229 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_2 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9176_1_229 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_9176_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_229 e) → @LE.le Real Real.instLE (ec99905_9176_1_229 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_2 e) → @LE.le Real Real.instLE (ec99905_9176_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_229 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_2 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_229 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_2 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_9176_1_229 e) (ec99905_9176_1_2 e)

private theorem ec99905_9176_1_269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_235 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_2 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_235 e) → @LT.lt Real Real.instLT (ec99905_9176_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9176_1_235 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_2 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9176_1_235 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_9176_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_235 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_2 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_235 e) → @LE.le Real Real.instLE (ec99905_9176_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9176_1_235 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_2 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9176_1_235 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_9176_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_235 e) → @LE.le Real Real.instLE (ec99905_9176_1_235 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_2 e) → @LE.le Real Real.instLE (ec99905_9176_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_235 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_2 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_235 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_2 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_9176_1_235 e) (ec99905_9176_1_2 e)

private theorem ec99905_9176_1_272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_235 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_2 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_235 e) → @LE.le Real Real.instLE (ec99905_9176_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9176_1_235 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_2 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9176_1_235 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_9176_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_235 e) → @LE.le Real Real.instLE (ec99905_9176_1_235 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_2 e) → @LE.le Real Real.instLE (ec99905_9176_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_235 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_2 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_235 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_2 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9176_1_269 e).2.2.2.2

private theorem ec99905_9176_1_274 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_229 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_2 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_229 e) → @LE.le Real Real.instLE (ec99905_9176_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9176_1_229 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_2 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9176_1_229 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_9176_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_229 e) → @LE.le Real Real.instLE (ec99905_9176_1_229 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_2 e) → @LE.le Real Real.instLE (ec99905_9176_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_229 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_2 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_229 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_2 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9176_1_268 e).2.2.2.2

private theorem ec99905_9176_1_281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_53 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_227 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_53 e) (ec99905_9176_1_227 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_53 e) → @LT.lt Real Real.instLT (ec99905_9176_1_227 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_53 e) (ec99905_9176_1_227 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9176_1_53 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_227 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_53 e) (ec99905_9176_1_227 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9176_1_53 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_9176_1_227 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_53 e) (ec99905_9176_1_227 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_53 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_227 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_53 e) (ec99905_9176_1_227 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_53 e) → @LE.le Real Real.instLE (ec99905_9176_1_227 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_53 e) (ec99905_9176_1_227 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9176_1_53 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_227 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_53 e) (ec99905_9176_1_227 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9176_1_53 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_9176_1_227 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_53 e) (ec99905_9176_1_227 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_53 e) → @LE.le Real Real.instLE (ec99905_9176_1_53 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_53 e) (ec99905_9176_1_227 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_227 e) → @LE.le Real Real.instLE (ec99905_9176_1_227 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_53 e) (ec99905_9176_1_227 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_53 e) (ec99905_9176_1_227 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_53 e) (ec99905_9176_1_227 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_53 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_227 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_53 e) (ec99905_9176_1_227 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_53 e) (ec99905_9176_1_227 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_53 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_227 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_9176_1_53 e) (ec99905_9176_1_227 e)

private theorem ec99905_9176_1_308 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_236 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_236 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_9176_1_236 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_9176_1_50 e) ec99905_9176_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 500))).1

private theorem ec99905_9176_1_314 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_9176_1_48 ec99905_9176_1_301 ec99905_9176_1_48 ec99905_9176_1_301 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec99905_9176_1_48 ec99905_9176_1_301

private theorem ec99905_9176_1_316 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_9176_1_48 ec99905_9176_1_301 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_9176_1_48 ec99905_9176_1_301) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec99905_9176_1_48 ec99905_9176_1_301

private theorem ec99905_9176_1_317 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_9176_1_48 ec99905_9176_1_301 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_9176_1_48 ec99905_9176_1_301) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec99905_9176_1_48 ec99905_9176_1_301

private theorem ec99905_9176_1_318 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_9176_1_315 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_9176_1_315 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_9176_1_315

private theorem ec99905_9176_1_320 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_9176_1_315 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_9176_1_315 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99905_9176_1_315

private theorem ec99905_9176_1_325 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec99905_9176_1_32 (ec99905_9176_1_310 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec99905_9176_1_32 (ec99905_9176_1_310 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_32 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 804) ec99905_9176_1_32 (ec99905_9176_1_310 e)

private theorem ec99905_9176_1_326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec99905_9176_1_32 (ec99905_9176_1_310 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec99905_9176_1_32 (ec99905_9176_1_310 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_32 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 804) ec99905_9176_1_32 (ec99905_9176_1_310 e)

private theorem ec99905_9176_1_328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec99905_9176_1_32 (ec99905_9176_1_310 e) ec99905_9176_1_32 (ec99905_9176_1_310 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 804) ec99905_9176_1_32 (ec99905_9176_1_310 e)

private theorem ec99905_9176_1_360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9176_1_53 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9176_1_241 e) (ec99905_9176_1_53 e) (ec99905_9176_1_243 e) (ec99905_9176_1_27 e ec_h0)

private theorem ec99905_9176_1_361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_241 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_53 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_9176_1_241 e) (ec99905_9176_1_53 e) (ec99905_9176_1_27 e ec_h0) (ec99905_9176_1_243 e)

private theorem ec99905_9176_1_370 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_9176_1_62 (ec99905_9176_1_353 e) ec99905_9176_1_62 (ec99905_9176_1_353 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404004) ec99905_9176_1_62 (ec99905_9176_1_353 e)

private theorem ec99905_9176_1_372 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78630617104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78630617104) ec99905_9176_1_65 (ec99905_9176_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78630617104) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 78630617104) ec99905_9176_1_65 (ec99905_9176_1_354 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_65 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 78630617104) ec99905_9176_1_65 (ec99905_9176_1_354 e)

private theorem ec99905_9176_1_373 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78630617104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78630617104) ec99905_9176_1_65 (ec99905_9176_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78630617104) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78630617104) ec99905_9176_1_65 (ec99905_9176_1_354 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 78630617104) ec99905_9176_1_65 (ec99905_9176_1_354 e)

private theorem ec99905_9176_1_375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78630617104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78630617104) ec99905_9176_1_65 (ec99905_9176_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78630617104) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 78630617104) ec99905_9176_1_65 (ec99905_9176_1_354 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_65 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 78630617104) ec99905_9176_1_65 (ec99905_9176_1_354 e)

private theorem ec99905_9176_1_376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_9176_1_62 (ec99905_9176_1_353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_9176_1_62 (ec99905_9176_1_353 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_62 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404004) ec99905_9176_1_62 (ec99905_9176_1_353 e)

private theorem ec99905_9176_1_379 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78630617104) ec99905_9176_1_65 (ec99905_9176_1_354 e) ec99905_9176_1_65 (ec99905_9176_1_354 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 78630617104) ec99905_9176_1_65 (ec99905_9176_1_354 e)

private theorem ec99905_9176_1_380 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_9176_1_62 (ec99905_9176_1_353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_9176_1_62 (ec99905_9176_1_353 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_62 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404004) ec99905_9176_1_62 (ec99905_9176_1_353 e)

private theorem ec99905_9176_1_381 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_9176_1_62 (ec99905_9176_1_353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_9176_1_62 (ec99905_9176_1_353 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404004) ec99905_9176_1_62 (ec99905_9176_1_353 e)

private theorem ec99905_9176_1_382 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_369 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_369 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_9176_1_369 e)

private theorem ec99905_9176_1_383 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_378 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_378 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_9176_1_378 e)

private theorem ec99905_9176_1_386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9176_1_96 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9176_1_85 (ec99905_9176_1_96 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_9176_1_85 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_9176_1_85 ec99905_9176_1_52 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_9176_1_40))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_9176_1_40 (ec99905_9176_1_35 e) (ec99905_9176_1_28 e ec_h0).1).1

private theorem ec99905_9176_1_403 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_9176_1_61 (ec99905_9176_1_391 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec99905_9176_1_61 (ec99905_9176_1_391 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_61 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 26214662148) ec99905_9176_1_61 (ec99905_9176_1_391 e)

private theorem ec99905_9176_1_405 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_9176_1_61 (ec99905_9176_1_391 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_9176_1_61 (ec99905_9176_1_391 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 26214662148) ec99905_9176_1_61 (ec99905_9176_1_391 e)

private theorem ec99905_9176_1_406 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_9176_1_61 (ec99905_9176_1_391 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec99905_9176_1_61 (ec99905_9176_1_391 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_61 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 26214662148) ec99905_9176_1_61 (ec99905_9176_1_391 e)

private theorem ec99905_9176_1_407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_9176_1_61 (ec99905_9176_1_391 e) ec99905_9176_1_61 (ec99905_9176_1_391 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 26214662148) ec99905_9176_1_61 (ec99905_9176_1_391 e)

private theorem ec99905_9176_1_409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_404 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_404 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_9176_1_404 e)

private theorem ec99905_9176_1_413 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5153136117284872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5153136117284872) ec99905_9176_1_64 (ec99905_9176_1_396 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136117284872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5153136117284872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5153136117284872) ec99905_9176_1_64 (ec99905_9176_1_396 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_64 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5153136117284872) ec99905_9176_1_64 (ec99905_9176_1_396 e)

private theorem ec99905_9176_1_414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5153136117284872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5153136117284872) ec99905_9176_1_64 (ec99905_9176_1_396 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136117284872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5153136117284872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5153136117284872) ec99905_9176_1_64 (ec99905_9176_1_396 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_64 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5153136117284872) ec99905_9176_1_64 (ec99905_9176_1_396 e)

private theorem ec99905_9176_1_416 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5153136117284872) ec99905_9176_1_64 (ec99905_9176_1_396 e) ec99905_9176_1_64 (ec99905_9176_1_396 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5153136117284872) ec99905_9176_1_64 (ec99905_9176_1_396 e)

private theorem ec99905_9176_1_417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5153136117284872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5153136117284872) ec99905_9176_1_64 (ec99905_9176_1_396 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136117284872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5153136117284872) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5153136117284872) ec99905_9176_1_64 (ec99905_9176_1_396 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5153136117284872) ec99905_9176_1_64 (ec99905_9176_1_396 e)

private theorem ec99905_9176_1_419 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_415 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_415 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_415 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_9176_1_415 e)

private theorem ec99905_9176_1_422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_415 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_415 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_415 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_9176_1_415 e)

private theorem ec99905_9176_1_436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_273 e) → @LE.le Real Real.instLE (ec99905_9176_1_358 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_273 e) (ec99905_9176_1_358 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9176_1_273 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_358 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_273 e) (ec99905_9176_1_358 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9176_1_273 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_9176_1_358 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_273 e) (ec99905_9176_1_358 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_273 e) → @LE.le Real Real.instLE (ec99905_9176_1_273 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_273 e) (ec99905_9176_1_358 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9176_1_358 e) → @LE.le Real Real.instLE (ec99905_9176_1_358 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_273 e) (ec99905_9176_1_358 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_273 e) (ec99905_9176_1_358 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_273 e) (ec99905_9176_1_358 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_273 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_358 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_273 e) (ec99905_9176_1_358 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_273 e) (ec99905_9176_1_358 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_273 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_358 e))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_9176_1_273 e) (ec99905_9176_1_358 e)).2.2.2.2.2

private theorem ec99905_9176_1_440 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_9176_1_108 (ec99905_9176_1_424 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_9176_1_108 (ec99905_9176_1_424 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_108 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4002640) ec99905_9176_1_108 (ec99905_9176_1_424 e)

private theorem ec99905_9176_1_441 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_9176_1_108 (ec99905_9176_1_424 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_9176_1_108 (ec99905_9176_1_424 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_108 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4002640) ec99905_9176_1_108 (ec99905_9176_1_424 e)

private theorem ec99905_9176_1_442 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_9176_1_108 (ec99905_9176_1_424 e) ec99905_9176_1_108 (ec99905_9176_1_424 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4002640) ec99905_9176_1_108 (ec99905_9176_1_424 e)

private theorem ec99905_9176_1_443 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_9176_1_108 (ec99905_9176_1_424 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_9176_1_108 (ec99905_9176_1_424 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4002640) ec99905_9176_1_108 (ec99905_9176_1_424 e)

private theorem ec99905_9176_1_446 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_445 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_445 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_445 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_9176_1_445 e)

private theorem ec99905_9176_1_447 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_445 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_445 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_9176_1_445 e)

private theorem ec99905_9176_1_448 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_445 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_445 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_9176_1_445 e)

private theorem ec99905_9176_1_449 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_445 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_445 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_445 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_9176_1_445 e)

private theorem ec99905_9176_1_450 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_404 e) ec99905_9176_1_52 ec99905_9176_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_404 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_9176_1_52) (Nat.mul n ec99905_9176_1_148) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_9176_1_404 e) ec99905_9176_1_52 ec99905_9176_1_148

private theorem ec99905_9176_1_451 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_445 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_445 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_445 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_9176_1_445 e)

private theorem ec99905_9176_1_452 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_445 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_445 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_9176_1_445 e)

private theorem ec99905_9176_1_454 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5153136121741316) ec99905_9176_1_72 (ec99905_9176_1_430 e) ec99905_9176_1_72 (ec99905_9176_1_430 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5153136121741316) ec99905_9176_1_72 (ec99905_9176_1_430 e)

private theorem ec99905_9176_1_456 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5153136121741316) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5153136121741316) ec99905_9176_1_72 (ec99905_9176_1_430 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136121741316) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5153136121741316) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5153136121741316) ec99905_9176_1_72 (ec99905_9176_1_430 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_72 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5153136121741316) ec99905_9176_1_72 (ec99905_9176_1_430 e)

private theorem ec99905_9176_1_457 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5153136121741316) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5153136121741316) ec99905_9176_1_72 (ec99905_9176_1_430 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136121741316) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5153136121741316) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5153136121741316) ec99905_9176_1_72 (ec99905_9176_1_430 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_72 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5153136121741316) ec99905_9176_1_72 (ec99905_9176_1_430 e)

private theorem ec99905_9176_1_458 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5153136121741316) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5153136121741316) ec99905_9176_1_72 (ec99905_9176_1_430 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136121741316) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5153136121741316) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5153136121741316) ec99905_9176_1_72 (ec99905_9176_1_430 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5153136121741316) ec99905_9176_1_72 (ec99905_9176_1_430 e)

private theorem ec99905_9176_1_459 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_455 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_455 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_9176_1_455 e)

private theorem ec99905_9176_1_460 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_455 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_455 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_455 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_9176_1_455 e)

private theorem ec99905_9176_1_464 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78630617100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78630617100) ec99905_9176_1_103 (ec99905_9176_1_444 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78630617100) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78630617100) ec99905_9176_1_103 (ec99905_9176_1_444 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 78630617100) ec99905_9176_1_103 (ec99905_9176_1_444 e)

private theorem ec99905_9176_1_465 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78630617100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78630617100) ec99905_9176_1_103 (ec99905_9176_1_444 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78630617100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 78630617100) ec99905_9176_1_103 (ec99905_9176_1_444 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_103 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 78630617100) ec99905_9176_1_103 (ec99905_9176_1_444 e)

private theorem ec99905_9176_1_466 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78630617100) ec99905_9176_1_103 (ec99905_9176_1_444 e) ec99905_9176_1_103 (ec99905_9176_1_444 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 78630617100) ec99905_9176_1_103 (ec99905_9176_1_444 e)

private theorem ec99905_9176_1_467 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78630617100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78630617100) ec99905_9176_1_103 (ec99905_9176_1_444 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78630617100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 78630617100) ec99905_9176_1_103 (ec99905_9176_1_444 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_103 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 78630617100) ec99905_9176_1_103 (ec99905_9176_1_444 e)

private theorem ec99905_9176_1_468 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_463 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_463 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_463 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_9176_1_463 e)

private theorem ec99905_9176_1_473 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_455 e) ec99905_9176_1_52 ec99905_9176_1_116 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_455 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_9176_1_52) (Nat.mul n ec99905_9176_1_116) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_9176_1_455 e) ec99905_9176_1_52 ec99905_9176_1_116

private theorem ec99905_9176_1_477 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_229 e) (ec99905_9176_1_2 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9176_1_268 e).1 ((ec99905_9176_1_200 e).1 (ec99905_9176_1_360 e ec_h0)) (ec99905_9176_1_197 e ec_h0)

private theorem ec99905_9176_1_479 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_9176_1_48 ec99905_9176_1_301 ec99905_9176_1_17 ec99905_9176_1_151 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec99905_9176_1_48 ec99905_9176_1_301 ec99905_9176_1_17 ec99905_9176_1_224 ec99905_9176_1_151 ec99905_9176_1_314

private theorem ec99905_9176_1_486 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec99905_9176_1_32 (ec99905_9176_1_310 e) ec99905_9176_1_4 (ec99905_9176_1_267 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 804) ec99905_9176_1_32 (ec99905_9176_1_310 e) ec99905_9176_1_4 (ec99905_9176_1_96 e) (ec99905_9176_1_267 e) (ec99905_9176_1_328 e)

private theorem ec99905_9176_1_488 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_9176_1_70 (ec99905_9176_1_480 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_9176_1_70 (ec99905_9176_1_480 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_70 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec99905_9176_1_70 (ec99905_9176_1_480 e)

private theorem ec99905_9176_1_490 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_9176_1_70 (ec99905_9176_1_480 e) ec99905_9176_1_70 (ec99905_9176_1_480 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec99905_9176_1_70 (ec99905_9176_1_480 e)

private theorem ec99905_9176_1_491 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_9176_1_70 (ec99905_9176_1_480 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_9176_1_70 (ec99905_9176_1_480 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec99905_9176_1_70 (ec99905_9176_1_480 e)

private theorem ec99905_9176_1_492 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_9176_1_70 (ec99905_9176_1_480 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_9176_1_70 (ec99905_9176_1_480 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_70 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec99905_9176_1_70 (ec99905_9176_1_480 e)

private theorem ec99905_9176_1_503 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9176_1_235 e) (ec99905_9176_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_235 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9176_1_2 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9176_1_272 e).2.2.2.2.2.2.1 ((ec99905_9176_1_269 e).1 ((ec99905_9176_1_199 e).1 (ec99905_9176_1_360 e ec_h0)) (ec99905_9176_1_197 e ec_h0))

private theorem ec99905_9176_1_516 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78630617104) ec99905_9176_1_65 (ec99905_9176_1_354 e) ec99905_9176_1_44 (ec99905_9176_1_311 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_373 e ec99905_9176_1_44 (ec99905_9176_1_88 e) (ec99905_9176_1_311 e) (ec99905_9176_1_379 e)

private theorem ec99905_9176_1_517 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_9176_1_62 (ec99905_9176_1_353 e) ec99905_9176_1_45 (ec99905_9176_1_312 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_381 e ec99905_9176_1_45 (ec99905_9176_1_75 e) (ec99905_9176_1_312 e) (ec99905_9176_1_370 e)

private theorem ec99905_9176_1_531 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_9176_1_61 (ec99905_9176_1_391 e) ec99905_9176_1_37 (ec99905_9176_1_307 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_405 e ec99905_9176_1_37 (ec99905_9176_1_244 e) (ec99905_9176_1_307 e) (ec99905_9176_1_407 e)

private theorem ec99905_9176_1_534 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5153136117284872) ec99905_9176_1_64 (ec99905_9176_1_396 e) ec99905_9176_1_41 (ec99905_9176_1_330 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_417 e ec99905_9176_1_41 ec99905_9176_1_215 (ec99905_9176_1_330 e) (ec99905_9176_1_416 e)

private theorem ec99905_9176_1_540 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_9176_1_108 (ec99905_9176_1_424 e) ec99905_9176_1_59 ec99905_9176_1_343 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_443 e ec99905_9176_1_59 (ec99905_9176_1_244 e) ec99905_9176_1_343 (ec99905_9176_1_442 e)

private theorem ec99905_9176_1_541 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78630617104) ec99905_9176_1_65 (ec99905_9176_1_354 e) ec99905_9176_1_13 ec99905_9176_1_140 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_373 e ec99905_9176_1_13 (ec99905_9176_1_245 e) ec99905_9176_1_140 (ec99905_9176_1_516 e)

private theorem ec99905_9176_1_542 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_9176_1_62 (ec99905_9176_1_353 e) ec99905_9176_1_10 ec99905_9176_1_155 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_381 e ec99905_9176_1_10 (ec99905_9176_1_244 e) ec99905_9176_1_155 (ec99905_9176_1_517 e)

private theorem ec99905_9176_1_543 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5153136121741316) ec99905_9176_1_72 (ec99905_9176_1_430 e) ec99905_9176_1_38 (ec99905_9176_1_333 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_458 e ec99905_9176_1_38 (ec99905_9176_1_290 e) (ec99905_9176_1_333 e) (ec99905_9176_1_454 e)

private theorem ec99905_9176_1_547 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78630617100) ec99905_9176_1_103 (ec99905_9176_1_444 e) ec99905_9176_1_63 (ec99905_9176_1_367 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_464 e ec99905_9176_1_63 (ec99905_9176_1_245 e) (ec99905_9176_1_367 e) (ec99905_9176_1_466 e)

private theorem ec99905_9176_1_550 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_9176_1_61 (ec99905_9176_1_391 e) ec99905_9176_1_12 (ec99905_9176_1_270 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_405 e ec99905_9176_1_12 ec99905_9176_1_52 (ec99905_9176_1_270 e) (ec99905_9176_1_531 e)

private theorem ec99905_9176_1_551 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec99905_9176_1_61 (ec99905_9176_1_391 e)) ec99905_9176_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_61 ec99905_9176_1_12) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_406 e ec99905_9176_1_12 ec99905_9176_1_52 (ec99905_9176_1_270 e) (ec99905_9176_1_531 e)

private theorem ec99905_9176_1_552 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5153136117284872) ec99905_9176_1_64 (ec99905_9176_1_396 e) ec99905_9176_1_11 ec99905_9176_1_134 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_417 e ec99905_9176_1_11 (ec99905_9176_1_290 e) ec99905_9176_1_134 (ec99905_9176_1_534 e)

private theorem ec99905_9176_1_556 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_9176_1_70 (ec99905_9176_1_480 e) ec99905_9176_1_34 (ec99905_9176_1_461 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_491 e ec99905_9176_1_34 ec99905_9176_1_215 (ec99905_9176_1_461 e) (ec99905_9176_1_490 e)

private theorem ec99905_9176_1_558 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_9176_1_108 (ec99905_9176_1_424 e) ec99905_9176_1_31 ec99905_9176_1_240 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_443 e ec99905_9176_1_31 ec99905_9176_1_224 ec99905_9176_1_240 (ec99905_9176_1_540 e)

private theorem ec99905_9176_1_560 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5153136121741316) ec99905_9176_1_72 (ec99905_9176_1_430 e) ec99905_9176_1_18 ec99905_9176_1_142 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_458 e ec99905_9176_1_18 (ec99905_9176_1_294 e) ec99905_9176_1_142 (ec99905_9176_1_543 e)

private theorem ec99905_9176_1_562 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5153136117284872) ec99905_9176_1_64 (ec99905_9176_1_396 e)) ec99905_9176_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_64 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_413 e (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5153136117284872)) (ec99905_9176_1_552 e)

private theorem ec99905_9176_1_567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78630617100) ec99905_9176_1_103 (ec99905_9176_1_444 e) ec99905_9176_1_47 (ec99905_9176_1_337 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_464 e ec99905_9176_1_47 (ec99905_9176_1_36 e) (ec99905_9176_1_337 e) (ec99905_9176_1_547 e)

private theorem ec99905_9176_1_571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_9176_1_108 (ec99905_9176_1_424 e) ec99905_9176_1_19 ec99905_9176_1_139 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_443 e ec99905_9176_1_19 ec99905_9176_1_82 ec99905_9176_1_139 (ec99905_9176_1_558 e)

private theorem ec99905_9176_1_572 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5153136121741316) ec99905_9176_1_72 (ec99905_9176_1_430 e)) ec99905_9176_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_72 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_457 e (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5153136121741316)) (ec99905_9176_1_560 e)

private theorem ec99905_9176_1_575 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_9176_1_70 (ec99905_9176_1_480 e)) (ec99905_9176_1_290 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_70 ec99905_9176_1_6) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_488 e ec99905_9176_1_6 (ec99905_9176_1_290 e) (ec99905_9176_1_368 e) (ec99905_9176_1_556 e)

private theorem ec99905_9176_1_576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78630617100) ec99905_9176_1_103 (ec99905_9176_1_444 e) ec99905_9176_1_7 ec99905_9176_1_152 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_464 e ec99905_9176_1_7 (ec99905_9176_1_294 e) ec99905_9176_1_152 (ec99905_9176_1_567 e)

private theorem ec99905_9176_1_577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_9176_1_70 (ec99905_9176_1_480 e) ec99905_9176_1_6 (ec99905_9176_1_368 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_491 e ec99905_9176_1_6 (ec99905_9176_1_290 e) (ec99905_9176_1_368 e) (ec99905_9176_1_556 e)

private theorem ec99905_9176_1_578 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_9176_1_108 (ec99905_9176_1_424 e)) ec99905_9176_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_108 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_440 e (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_9176_1_571 e)

private theorem ec99905_9176_1_592 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_323 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)

private theorem ec99905_9176_1_593 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) ec99905_9176_1_323 (ec99905_9176_1_590 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)

private theorem ec99905_9176_1_594 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_323 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)

private theorem ec99905_9176_1_596 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123911387463680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123911387463680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)

private theorem ec99905_9176_1_597 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_9176_1_595 e)

private theorem ec99905_9176_1_598 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_9176_1_595 e)

private theorem ec99905_9176_1_599 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_9176_1_595 e)

private theorem ec99905_9176_1_600 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_9176_1_595 e)

private theorem ec99905_9176_1_601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_9176_1_595 e)

private theorem ec99905_9176_1_602 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_9176_1_595 e)

private theorem ec99905_9176_1_603 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_9176_1_595 e)

private theorem ec99905_9176_1_604 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_9176_1_595 e)

private theorem ec99905_9176_1_605 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_9176_1_595 e)

private theorem ec99905_9176_1_606 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) ec99905_9176_1_52 ec99905_9176_1_332 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_9176_1_52) (Nat.mul n ec99905_9176_1_332) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_603 e ec99905_9176_1_52 ec99905_9176_1_332

private theorem ec99905_9176_1_607 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) ec99905_9176_1_224 ec99905_9176_1_345 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_9176_1_224) (Nat.mul n ec99905_9176_1_345) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_603 e ec99905_9176_1_224 ec99905_9176_1_345

private theorem ec99905_9176_1_610 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec99905_9176_1_78 (ec99905_9176_1_244 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 404004) ec99905_9176_1_62 (ec99905_9176_1_353 e) (Nat.add ec99905_9176_1_266 ec99905_9176_1_258) ec99905_9176_1_78 (ec99905_9176_1_244 e) (Nat.mul (nat_lit 100000) ec99905_9176_1_114) (ec99905_9176_1_87 ec99905_9176_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_9176_1_378 e) ec99905_9176_1_52 ec99905_9176_1_114 (nat_lit 100000) (ec99905_9176_1_376 e (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_9176_1_542 e))) (ec99905_9176_1_380 e ec99905_9176_1_10 (ec99905_9176_1_244 e) ec99905_9176_1_155 (ec99905_9176_1_517 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_9176_1_378 e) ec99905_9176_1_266 ec99905_9176_1_258 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_9176_1_378 e) ec99905_9176_1_248 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_9176_1_378 e) ec99905_9176_1_86 (ec99905_9176_1_75 e) ec99905_9176_1_130 ec99905_9176_1_172 (ec99905_9176_1_383 e ec99905_9176_1_52 ec99905_9176_1_109 (nat_lit 100) (ec99905_9176_1_380 e (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_9176_1_542 e))) (ec99905_9176_1_376 e ec99905_9176_1_45 (ec99905_9176_1_75 e) (ec99905_9176_1_312 e) (ec99905_9176_1_370 e)) (ec99905_9176_1_111 ec99905_9176_1_226 (ec99905_9176_1_75 e) (ec99905_9176_1_111 ec99905_9176_1_214 ec99905_9176_1_226 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_9176_1_214 ec99905_9176_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_9176_1_214 ec99905_9176_1_52 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_9176_1_226 ec99905_9176_1_214 ec99905_9176_1_218.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_9176_1_219 (ec99905_9176_1_50 e) (ec99905_9176_1_20 e ec_h0) ec99905_9176_1_221)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_9176_1_378 e) (ec99905_9176_1_123 e) (ec99905_9176_1_244 e) ec99905_9176_1_192 ec99905_9176_1_131 (ec99905_9176_1_383 e (ec99905_9176_1_75 e) ec99905_9176_1_177 (nat_lit 1000) (ec99905_9176_1_380 e ec99905_9176_1_45 (ec99905_9176_1_75 e) (ec99905_9176_1_312 e) (ec99905_9176_1_370 e))) (ec99905_9176_1_376 e ec99905_9176_1_10 (ec99905_9176_1_244 e) ec99905_9176_1_155 (ec99905_9176_1_517 e)) (ec99905_9176_1_210 e)))

private theorem ec99905_9176_1_611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (ec99905_9176_1_88 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_323 ec99905_9176_1_319) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_592 e ec99905_9176_1_319 (ec99905_9176_1_88 e) (ec99905_9176_1_589 e) (ec99905_9176_1_593 e)

private theorem ec99905_9176_1_612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) ec99905_9176_1_319 (ec99905_9176_1_589 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_596 e ec99905_9176_1_319 (ec99905_9176_1_88 e) (ec99905_9176_1_589 e) (ec99905_9176_1_593 e)

private theorem ec99905_9176_1_613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) ec99905_9176_1_313 (ec99905_9176_1_587 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_596 e ec99905_9176_1_313 (ec99905_9176_1_75 e) (ec99905_9176_1_587 e) (ec99905_9176_1_612 e)

private theorem ec99905_9176_1_614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) ec99905_9176_1_309 (ec99905_9176_1_585 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_596 e ec99905_9176_1_309 (ec99905_9176_1_244 e) (ec99905_9176_1_585 e) (ec99905_9176_1_613 e)

private theorem ec99905_9176_1_615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9176_1_363 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_323 ec99905_9176_1_306) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_594 e ec99905_9176_1_306 (ec99905_9176_1_363 e) (ec99905_9176_1_584 e) (ec99905_9176_1_614 e)

private theorem ec99905_9176_1_616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (ec99905_9176_1_363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_323 ec99905_9176_1_306) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_592 e ec99905_9176_1_306 (ec99905_9176_1_363 e) (ec99905_9176_1_584 e) (ec99905_9176_1_614 e)

private theorem ec99905_9176_1_617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) ec99905_9176_1_306 (ec99905_9176_1_584 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_596 e ec99905_9176_1_306 (ec99905_9176_1_363 e) (ec99905_9176_1_584 e) (ec99905_9176_1_614 e)

private theorem ec99905_9176_1_618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (ec99905_9176_1_284 e) ec99905_9176_1_475 → @LT.lt Real Real.instLT (ec99905_9176_1_262 e) (ec99905_9176_1_284 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_431 ec99905_9176_1_475) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_601 e (ec99905_9176_1_262 e) (ec99905_9176_1_284 e) ec99905_9176_1_431 ec99905_9176_1_475 (ec99905_9176_1_605 e (ec99905_9176_1_244 e) ec99905_9176_1_428 (nat_lit 65536) (ec99905_9176_1_594 e ec99905_9176_1_309 (ec99905_9176_1_244 e) (ec99905_9176_1_585 e) (ec99905_9176_1_613 e)))

private theorem ec99905_9176_1_619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_463 e) (Nat.add ec99905_9176_1_162 ec99905_9176_1_204) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_9176_1_463 e) ec99905_9176_1_98 (ec99905_9176_1_245 e) ec99905_9176_1_162 ec99905_9176_1_204 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_9176_1_463 e) ec99905_9176_1_52 ec99905_9176_1_160 (nat_lit 19657654272) (ec99905_9176_1_465 e (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 78630617100)) (ec99905_9176_1_576 e))) (ec99905_9176_1_467 e ec99905_9176_1_63 (ec99905_9176_1_245 e) (ec99905_9176_1_367 e) (ec99905_9176_1_466 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 78630617104) ec99905_9176_1_65 (ec99905_9176_1_354 e) (Nat.add ec99905_9176_1_265 ec99905_9176_1_259) ec99905_9176_1_98 (ec99905_9176_1_245 e) (Nat.mul (nat_lit 19657654272) ec99905_9176_1_117) (ec99905_9176_1_91 ec99905_9176_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_9176_1_369 e) ec99905_9176_1_52 ec99905_9176_1_117 (nat_lit 19657654272) (ec99905_9176_1_375 e (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 78630617104)) (ec99905_9176_1_541 e))) (ec99905_9176_1_372 e ec99905_9176_1_13 (ec99905_9176_1_245 e) ec99905_9176_1_140 (ec99905_9176_1_516 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_9176_1_369 e) ec99905_9176_1_265 ec99905_9176_1_259 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_9176_1_369 e) ec99905_9176_1_254 Bool.true (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_9176_1_369 e) ec99905_9176_1_80 (ec99905_9176_1_88 e) ec99905_9176_1_133 ec99905_9176_1_178 (ec99905_9176_1_382 e ec99905_9176_1_52 ec99905_9176_1_120 (nat_lit 6552551424) (ec99905_9176_1_372 e (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 78630617104)) (ec99905_9176_1_541 e))) (ec99905_9176_1_375 e ec99905_9176_1_44 (ec99905_9176_1_88 e) (ec99905_9176_1_311 e) (ec99905_9176_1_379 e)) (ec99905_9176_1_104 (ec99905_9176_1_257 e) (ec99905_9176_1_88 e) (ec99905_9176_1_104 (ec99905_9176_1_236 e) (ec99905_9176_1_257 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 26214662148) ec99905_9176_1_61 (ec99905_9176_1_391 e) (Nat.add ec99905_9176_1_275 ec99905_9176_1_305) ec99905_9176_1_80 (ec99905_9176_1_236 e) (Nat.mul (nat_lit 6552551424) ec99905_9176_1_148) (ec99905_9176_1_81 (nat_lit 1)) (ec99905_9176_1_450 e (nat_lit 6552551424) (ec99905_9176_1_551 e)) (ec99905_9176_1_403 e (nat_lit 1) (ec99905_9176_1_236 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26214662148)) (ec99905_9176_1_550 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_9176_1_404 e) ec99905_9176_1_275 ec99905_9176_1_305 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_9176_1_404 e) ec99905_9176_1_264 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_9176_1_404 e) ec99905_9176_1_78 (ec99905_9176_1_244 e) ec99905_9176_1_164 ec99905_9176_1_174 (ec99905_9176_1_409 e ec99905_9176_1_52 ec99905_9176_1_159 (nat_lit 100000) (ec99905_9176_1_403 e ec99905_9176_1_12 ec99905_9176_1_52 (ec99905_9176_1_270 e) (ec99905_9176_1_531 e))) (ec99905_9176_1_406 e ec99905_9176_1_37 (ec99905_9176_1_244 e) (ec99905_9176_1_307 e) (ec99905_9176_1_407 e)) (ec99905_9176_1_610 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_9176_1_404 e) (ec99905_9176_1_262 e) (ec99905_9176_1_284 e) ec99905_9176_1_187 ec99905_9176_1_238 (ec99905_9176_1_409 e (ec99905_9176_1_244 e) ec99905_9176_1_173 (nat_lit 65536) (ec99905_9176_1_403 e ec99905_9176_1_37 (ec99905_9176_1_244 e) (ec99905_9176_1_307 e) (ec99905_9176_1_407 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_9176_1_404 e) (ec99905_9176_1_236 e) ec99905_9176_1_73 ec99905_9176_1_107 ec99905_9176_1_163 (ec99905_9176_1_406 e (nat_lit 1) (ec99905_9176_1_236 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26214662148)) (ec99905_9176_1_550 e)) (ec99905_9176_1_450 e (nat_lit 1048576) (ec99905_9176_1_551 e))) (ec99905_9176_1_308 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec99905_9176_1_257 e) (ec99905_9176_1_236 e) (ec99905_9176_1_242 e))) (ec99905_9176_1_361 e ec_h0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_9176_1_369 e) (ec99905_9176_1_126 e) (ec99905_9176_1_245 e) ec99905_9176_1_193 ec99905_9176_1_154 (ec99905_9176_1_382 e (ec99905_9176_1_88 e) ec99905_9176_1_170 (nat_lit 3) (ec99905_9176_1_372 e ec99905_9176_1_44 (ec99905_9176_1_88 e) (ec99905_9176_1_311 e) (ec99905_9176_1_379 e))) (ec99905_9176_1_375 e ec99905_9176_1_13 (ec99905_9176_1_245 e) ec99905_9176_1_140 (ec99905_9176_1_516 e)) (ec99905_9176_1_209 e))))

private theorem ec99905_9176_1_620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_463 e) ec99905_9176_1_374 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_463 e) (Nat.add ec99905_9176_1_279 ec99905_9176_1_374) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_468 e ec99905_9176_1_279 ec99905_9176_1_374 Bool.true Bool.false (ec99905_9176_1_619 e ec_h0)

private theorem ec99905_9176_1_621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_9176_1_282 (ec99905_9176_1_244 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4002640) ec99905_9176_1_108 (ec99905_9176_1_424 e) (Nat.add ec99905_9176_1_346 ec99905_9176_1_340) ec99905_9176_1_282 (ec99905_9176_1_244 e) (Nat.add ec99905_9176_1_179 ec99905_9176_1_202) (ec99905_9176_1_122 ec99905_9176_1_59) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_9176_1_445 e) ec99905_9176_1_82 ec99905_9176_1_232 ec99905_9176_1_179 ec99905_9176_1_202 (ec99905_9176_1_440 e ec99905_9176_1_19 ec99905_9176_1_82 ec99905_9176_1_139 (ec99905_9176_1_558 e)) (ec99905_9176_1_452 e ec99905_9176_1_224 ec99905_9176_1_191 (nat_lit 64) (ec99905_9176_1_440 e ec99905_9176_1_31 ec99905_9176_1_224 ec99905_9176_1_240 (ec99905_9176_1_540 e)))) (ec99905_9176_1_441 e ec99905_9176_1_59 (ec99905_9176_1_244 e) ec99905_9176_1_343 (ec99905_9176_1_442 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_9176_1_449 e ec99905_9176_1_346 ec99905_9176_1_340 Bool.true Bool.true (ec99905_9176_1_449 e ec99905_9176_1_211 ec99905_9176_1_293 Bool.false Bool.true (ec99905_9176_1_448 e ec99905_9176_1_190 Bool.false (nat_lit 9) (ec99905_9176_1_446 e ec99905_9176_1_82 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9176_1_165 (nat_lit 0) (ec99905_9176_1_441 e ec99905_9176_1_19 ec99905_9176_1_82 ec99905_9176_1_139 (ec99905_9176_1_558 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_9176_1_445 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec99905_9176_1_82 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec99905_9176_1_448 e ec99905_9176_1_276 Bool.true (nat_lit 63) (ec99905_9176_1_451 e ec99905_9176_1_230 ec99905_9176_1_84 ec99905_9176_1_208 ec99905_9176_1_168 (ec99905_9176_1_447 e ec99905_9176_1_224 ec99905_9176_1_189 (nat_lit 10) (ec99905_9176_1_441 e ec99905_9176_1_31 ec99905_9176_1_224 ec99905_9176_1_240 (ec99905_9176_1_540 e))) (ec99905_9176_1_452 e ec99905_9176_1_52 ec99905_9176_1_135 (nat_lit 7) (ec99905_9176_1_578 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec99905_9176_1_48 ec99905_9176_1_301 (Nat.add ec99905_9176_1_149 ec99905_9176_1_105) ec99905_9176_1_230 ec99905_9176_1_84 (Nat.mul (nat_lit 10) ec99905_9176_1_118) (Nat.mul (nat_lit 7) ec99905_9176_1_66) (ec99905_9176_1_320 ec99905_9176_1_224 ec99905_9176_1_118 (nat_lit 10) (ec99905_9176_1_316 ec99905_9176_1_17 ec99905_9176_1_224 ec99905_9176_1_151 ec99905_9176_1_314)) (ec99905_9176_1_318 ec99905_9176_1_52 ec99905_9176_1_66 (nat_lit 7) (ec99905_9176_1_317 (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_9176_1_479)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_9176_1_315 ec99905_9176_1_237 ec99905_9176_1_92 ec99905_9176_1_149 ec99905_9176_1_105 (ec99905_9176_1_318 ec99905_9176_1_224 ec99905_9176_1_121 (nat_lit 100) (ec99905_9176_1_317 ec99905_9176_1_17 ec99905_9176_1_224 ec99905_9176_1_151 ec99905_9176_1_314)) (ec99905_9176_1_320 ec99905_9176_1_52 ec99905_9176_1_68 (nat_lit 70) (ec99905_9176_1_316 (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_9176_1_479)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec99905_9176_1_449 e ec99905_9176_1_292 ec99905_9176_1_195 Bool.false Bool.true (ec99905_9176_1_448 e ec99905_9176_1_277 Bool.false (nat_lit 9) (ec99905_9176_1_446 e ec99905_9176_1_78 (ec99905_9176_1_244 e) ec99905_9176_1_183 ec99905_9176_1_207 (ec99905_9176_1_447 e ec99905_9176_1_52 ec99905_9176_1_157 (nat_lit 100000) (ec99905_9176_1_441 e (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_9176_1_571 e))) (ec99905_9176_1_440 e ec99905_9176_1_59 (ec99905_9176_1_244 e) ec99905_9176_1_343 (ec99905_9176_1_442 e)) (ec99905_9176_1_610 e ec_h0))) (ec99905_9176_1_448 e ec99905_9176_1_166 Bool.true (nat_lit 999551) (ec99905_9176_1_451 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9176_1_52 (nat_lit 0) ec99905_9176_1_135 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_9176_1_445 e)) (ec99905_9176_1_578 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec99905_9176_1_622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_9176_1_236 e) ec99905_9176_1_77 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_9176_1_236 e) ec99905_9176_1_77) (ec99905_9176_1_244 e) ec99905_9176_1_282 (ec99905_9176_1_42 (nat_lit 64) (ec99905_9176_1_236 e) ec99905_9176_1_52 ((ec99905_9176_1_198 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9176_1_219 (ec99905_9176_1_50 e) ec99905_9176_1_221 (ec99905_9176_1_20 e ec_h0)))) (ec99905_9176_1_621 e ec_h0)

private theorem ec99905_9176_1_623 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_9176_1_77 (ec99905_9176_1_236 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_9176_1_236 e) ec99905_9176_1_77 (ec99905_9176_1_622 e ec_h0)

private theorem ec99905_9176_1_624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_294 e) ec99905_9176_1_233) ec99905_9176_1_471 → @LE.le Real Real.instLE (ec99905_9176_1_363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_294 e) ec99905_9176_1_233) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_426 ec99905_9176_1_471) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_597 e (ec99905_9176_1_363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_294 e) ec99905_9176_1_233) ec99905_9176_1_426 ec99905_9176_1_471 (ec99905_9176_1_615 e)

private theorem ec99905_9176_1_625 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (ec99905_9176_1_283 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_323 ec99905_9176_1_300) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_592 e ec99905_9176_1_300 (ec99905_9176_1_283 e) (ec99905_9176_1_583 e) (ec99905_9176_1_617 e)

private theorem ec99905_9176_1_626 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9176_1_283 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_323 ec99905_9176_1_300) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_594 e ec99905_9176_1_300 (ec99905_9176_1_283 e) (ec99905_9176_1_583 e) (ec99905_9176_1_617 e)

private theorem ec99905_9176_1_627 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) ec99905_9176_1_300 (ec99905_9176_1_583 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_596 e ec99905_9176_1_300 (ec99905_9176_1_283 e) (ec99905_9176_1_583 e) (ec99905_9176_1_617 e)

private theorem ec99905_9176_1_628 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (ec99905_9176_1_295 e) ec99905_9176_1_342 → @Eq Real (ec99905_9176_1_283 e) (ec99905_9176_1_295 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_421 ec99905_9176_1_342) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_599 e (ec99905_9176_1_283 e) (ec99905_9176_1_295 e) ec99905_9176_1_421 ec99905_9176_1_342 (ec99905_9176_1_626 e)

private theorem ec99905_9176_1_629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (ec99905_9176_1_363 e) ec99905_9176_1_425 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_283 e) (ec99905_9176_1_363 e)) (Nat.add ec99905_9176_1_423 ec99905_9176_1_425) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_600 e (ec99905_9176_1_283 e) (ec99905_9176_1_363 e) ec99905_9176_1_423 ec99905_9176_1_425 (ec99905_9176_1_625 e)

private theorem ec99905_9176_1_630 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_463 e) (Nat.add ec99905_9176_1_279 ec99905_9176_1_374) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_620 e ec_h0 (ec99905_9176_1_468 e ec99905_9176_1_205 ec99905_9176_1_322 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_9176_1_463 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9176_1_36 e) (nat_lit 0) ec99905_9176_1_194 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_9176_1_463 e)) (ec99905_9176_1_467 e ec99905_9176_1_47 (ec99905_9176_1_36 e) (ec99905_9176_1_337 e) (ec99905_9176_1_547 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9176_1_82 (ec99905_9176_1_36 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_9176_1_82 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_9176_1_52 (ec99905_9176_1_2 e) (ec99905_9176_1_29 e ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_9176_1_463 e) (ec99905_9176_1_280 e) (ec99905_9176_1_294 e) ec99905_9176_1_289 ec99905_9176_1_169 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_9176_1_463 e) (ec99905_9176_1_245 e) (ec99905_9176_1_36 e) ec99905_9176_1_206 ec99905_9176_1_188 (ec99905_9176_1_465 e ec99905_9176_1_63 (ec99905_9176_1_245 e) (ec99905_9176_1_367 e) (ec99905_9176_1_466 e)) (ec99905_9176_1_465 e ec99905_9176_1_47 (ec99905_9176_1_36 e) (ec99905_9176_1_337 e) (ec99905_9176_1_547 e))) (ec99905_9176_1_467 e ec99905_9176_1_7 (ec99905_9176_1_294 e) ec99905_9176_1_152 (ec99905_9176_1_567 e)) (ec99905_9176_1_503 e ec_h0)))

private theorem ec99905_9176_1_631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) ec99905_9176_1_298 (ec99905_9176_1_582 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_596 e ec99905_9176_1_298 ec99905_9176_1_24 (ec99905_9176_1_582 e) (ec99905_9176_1_627 e)

private theorem ec99905_9176_1_632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) ec99905_9176_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_323 ec99905_9176_1_298) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_592 e ec99905_9176_1_298 ec99905_9176_1_24 (ec99905_9176_1_582 e) (ec99905_9176_1_627 e)

private theorem ec99905_9176_1_633 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9176_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_323 ec99905_9176_1_298) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_594 e ec99905_9176_1_298 ec99905_9176_1_24 (ec99905_9176_1_582 e) (ec99905_9176_1_627 e)

private theorem ec99905_9176_1_634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_9176_1_24)) (Nat.mul (nat_lit 256) ec99905_9176_1_412) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_605 e ec99905_9176_1_24 ec99905_9176_1_412 (nat_lit 256) (ec99905_9176_1_633 e)

private theorem ec99905_9176_1_635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_9176_1_24) (Nat.mul (nat_lit 2) ec99905_9176_1_411) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_603 e ec99905_9176_1_24 ec99905_9176_1_411 (nat_lit 2) (ec99905_9176_1_632 e)

private theorem ec99905_9176_1_636 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_9176_1_98 (ec99905_9176_1_294 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 78630617100) ec99905_9176_1_103 (ec99905_9176_1_444 e) (Nat.add ec99905_9176_1_279 ec99905_9176_1_374) ec99905_9176_1_98 (ec99905_9176_1_294 e) (Nat.mul (nat_lit 19657654272) ec99905_9176_1_158) (ec99905_9176_1_127 ec99905_9176_1_7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_9176_1_463 e) ec99905_9176_1_52 ec99905_9176_1_158 (nat_lit 19657654272) (ec99905_9176_1_467 e (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 78630617100)) (ec99905_9176_1_576 e))) (ec99905_9176_1_465 e ec99905_9176_1_7 (ec99905_9176_1_294 e) ec99905_9176_1_152 (ec99905_9176_1_567 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_9176_1_630 e ec_h0)

private theorem ec99905_9176_1_637 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9176_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_323 ec99905_9176_1_286) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_594 e ec99905_9176_1_286 ec99905_9176_1_23 (ec99905_9176_1_581 e) (ec99905_9176_1_631 e)

private theorem ec99905_9176_1_638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) ec99905_9176_1_286 (ec99905_9176_1_581 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_596 e ec99905_9176_1_286 ec99905_9176_1_23 (ec99905_9176_1_581 e) (ec99905_9176_1_631 e)

private theorem ec99905_9176_1_639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) ec99905_9176_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_323 ec99905_9176_1_286) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_592 e ec99905_9176_1_286 ec99905_9176_1_23 (ec99905_9176_1_581 e) (ec99905_9176_1_631 e)

private theorem ec99905_9176_1_640 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9176_1_244 e) (ec99905_9176_1_123 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_435 ec99905_9176_1_427) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_604 e (ec99905_9176_1_123 e) (ec99905_9176_1_244 e) ec99905_9176_1_435 ec99905_9176_1_427 (ec99905_9176_1_605 e (ec99905_9176_1_75 e) ec99905_9176_1_432 (nat_lit 1000) (ec99905_9176_1_594 e ec99905_9176_1_313 (ec99905_9176_1_75 e) (ec99905_9176_1_587 e) (ec99905_9176_1_612 e))) (ec99905_9176_1_592 e ec99905_9176_1_309 (ec99905_9176_1_244 e) (ec99905_9176_1_585 e) (ec99905_9176_1_613 e))

private theorem ec99905_9176_1_641 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_435 ec99905_9176_1_427) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_640 e (ec99905_9176_1_210 e)

private theorem ec99905_9176_1_642 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9176_1_224) ec99905_9176_1_349 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_9176_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9176_1_224) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_418 ec99905_9176_1_349) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_597 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_9176_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9176_1_224) ec99905_9176_1_418 ec99905_9176_1_349 (ec99905_9176_1_634 e)

private theorem ec99905_9176_1_643 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_455 e) (Nat.add ec99905_9176_1_132 ec99905_9176_1_137) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_460 e ec99905_9176_1_98 (ec99905_9176_1_294 e) ec99905_9176_1_132 ec99905_9176_1_137 (ec99905_9176_1_459 e ec99905_9176_1_52 ec99905_9176_1_102 (nat_lit 19657654272) (ec99905_9176_1_456 e (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5153136121741316)) (ec99905_9176_1_560 e))) (ec99905_9176_1_457 e ec99905_9176_1_18 (ec99905_9176_1_294 e) ec99905_9176_1_142 (ec99905_9176_1_543 e)) (ec99905_9176_1_636 e ec_h0)

private theorem ec99905_9176_1_644 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_455 e) (Nat.mul (Nat.succ (nat_lit 65535)) ec99905_9176_1_228) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_9176_1_455 e) ec99905_9176_1_228 Bool.true (nat_lit 65535) (ec99905_9176_1_643 e ec_h0)

private theorem ec99905_9176_1_645 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_455 e) ec99905_9176_1_304 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_455 e) (Nat.add ec99905_9176_1_256 ec99905_9176_1_304) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_9176_1_455 e) ec99905_9176_1_256 ec99905_9176_1_304 Bool.true Bool.true (ec99905_9176_1_644 e ec_h0)

private theorem ec99905_9176_1_646 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_9176_1_24) ec99905_9176_1_420 → @Eq Real ec99905_9176_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_9176_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_408 ec99905_9176_1_420) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_599 e ec99905_9176_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_9176_1_24) ec99905_9176_1_408 ec99905_9176_1_420 (ec99905_9176_1_637 e)

private theorem ec99905_9176_1_647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.mul (Nat.succ (nat_lit 65535)) ec99905_9176_1_515) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_602 e ec99905_9176_1_515 Bool.false (nat_lit 65535) (ec99905_9176_1_641 e)

private theorem ec99905_9176_1_648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (ec99905_9176_1_453 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_323 ec99905_9176_1_278) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_592 e ec99905_9176_1_278 (ec99905_9176_1_453 e) (ec99905_9176_1_573 e) (ec99905_9176_1_638 e)

private theorem ec99905_9176_1_649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) ec99905_9176_1_278 (ec99905_9176_1_573 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_596 e ec99905_9176_1_278 (ec99905_9176_1_453 e) (ec99905_9176_1_573 e) (ec99905_9176_1_638 e)

private theorem ec99905_9176_1_650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9176_1_453 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_323 ec99905_9176_1_278) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_594 e ec99905_9176_1_278 (ec99905_9176_1_453 e) (ec99905_9176_1_573 e) (ec99905_9176_1_638 e)

private theorem ec99905_9176_1_651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_455 e) (Nat.add ec99905_9176_1_256 ec99905_9176_1_304) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_645 e ec_h0 (ec99905_9176_1_460 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9176_1_294 e)) (ec99905_9176_1_291 e ec99905_9176_1_73) ec99905_9176_1_176 ec99905_9176_1_252 (ec99905_9176_1_459 e (ec99905_9176_1_294 e) ec99905_9176_1_136 (nat_lit 65536) (ec99905_9176_1_456 e ec99905_9176_1_18 (ec99905_9176_1_294 e) ec99905_9176_1_142 (ec99905_9176_1_543 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_9176_1_455 e) (ec99905_9176_1_290 e) ec99905_9176_1_73 ec99905_9176_1_167 ec99905_9176_1_146 (ec99905_9176_1_457 e ec99905_9176_1_38 (ec99905_9176_1_290 e) (ec99905_9176_1_333 e) (ec99905_9176_1_454 e)) (ec99905_9176_1_473 e (nat_lit 1048576) (ec99905_9176_1_572 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_9176_1_290 e)).2.1 ((ec99905_9176_1_272 e).1 ((ec99905_9176_1_196 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_9176_1_1 e)).1) (ec99905_9176_1_225 e ec_h0))))

private theorem ec99905_9176_1_652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_283 e) (ec99905_9176_1_363 e)) ec99905_9176_1_514 → @Eq Real (ec99905_9176_1_453 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_283 e) (ec99905_9176_1_363 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_400 ec99905_9176_1_514) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_599 e (ec99905_9176_1_453 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_283 e) (ec99905_9176_1_363 e)) ec99905_9176_1_400 ec99905_9176_1_514 (ec99905_9176_1_650 e)

private theorem ec99905_9176_1_653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) ec99905_9176_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_323 ec99905_9176_1_271) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_592 e ec99905_9176_1_271 ec99905_9176_1_22 (ec99905_9176_1_570 e) (ec99905_9176_1_649 e)

private theorem ec99905_9176_1_654 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) ec99905_9176_1_271 (ec99905_9176_1_570 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_596 e ec99905_9176_1_271 ec99905_9176_1_22 (ec99905_9176_1_570 e) (ec99905_9176_1_649 e)

private theorem ec99905_9176_1_655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9176_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_323 ec99905_9176_1_271) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_594 e ec99905_9176_1_271 ec99905_9176_1_22 (ec99905_9176_1_570 e) (ec99905_9176_1_649 e)

private theorem ec99905_9176_1_656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_9176_1_76 (ec99905_9176_1_290 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5153136121741316) ec99905_9176_1_72 (ec99905_9176_1_430 e) (Nat.add ec99905_9176_1_256 ec99905_9176_1_304) ec99905_9176_1_76 (ec99905_9176_1_290 e) (Nat.mul (nat_lit 1288284029321216) ec99905_9176_1_116) (ec99905_9176_1_101 ec99905_9176_1_38) (ec99905_9176_1_473 e (nat_lit 1288284029321216) (ec99905_9176_1_572 e)) (ec99905_9176_1_456 e ec99905_9176_1_38 (ec99905_9176_1_290 e) (ec99905_9176_1_333 e) (ec99905_9176_1_454 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_9176_1_651 e ec_h0)

private theorem ec99905_9176_1_657 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec99905_9176_1_22) (Nat.mul (nat_lit 3) ec99905_9176_1_398) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_603 e ec99905_9176_1_22 ec99905_9176_1_398 (nat_lit 3) (ec99905_9176_1_653 e)

private theorem ec99905_9176_1_658 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) ec99905_9176_1_224 ec99905_9176_1_345 → @Eq Real ec99905_9176_1_22 ec99905_9176_1_224 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_397 ec99905_9176_1_345) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_599 e ec99905_9176_1_22 ec99905_9176_1_224 ec99905_9176_1_397 ec99905_9176_1_345 (ec99905_9176_1_655 e)

private theorem ec99905_9176_1_659 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) ec99905_9176_1_263 (ec99905_9176_1_569 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_596 e ec99905_9176_1_263 ec99905_9176_1_26 (ec99905_9176_1_569 e) (ec99905_9176_1_654 e)

private theorem ec99905_9176_1_660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9176_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_323 ec99905_9176_1_263) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_594 e ec99905_9176_1_263 ec99905_9176_1_26 (ec99905_9176_1_569 e) (ec99905_9176_1_654 e)

private theorem ec99905_9176_1_661 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) ec99905_9176_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_323 ec99905_9176_1_263) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_592 e ec99905_9176_1_263 ec99905_9176_1_26 (ec99905_9176_1_569 e) (ec99905_9176_1_654 e)

private theorem ec99905_9176_1_662 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_415 e) (Nat.add ec99905_9176_1_156 ec99905_9176_1_153) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_419 e ec99905_9176_1_76 (ec99905_9176_1_290 e) ec99905_9176_1_156 ec99905_9176_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_9176_1_415 e) ec99905_9176_1_52 ec99905_9176_1_113 (nat_lit 1288284029321216) (ec99905_9176_1_414 e (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5153136117284872)) (ec99905_9176_1_552 e))) (ec99905_9176_1_413 e ec99905_9176_1_11 (ec99905_9176_1_290 e) ec99905_9176_1_134 (ec99905_9176_1_534 e)) (ec99905_9176_1_656 e ec_h0)

private theorem ec99905_9176_1_663 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_415 e) ec99905_9176_1_185 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_415 e) (Nat.add ec99905_9176_1_234 ec99905_9176_1_185) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_422 e ec99905_9176_1_234 ec99905_9176_1_185 Bool.true Bool.true (ec99905_9176_1_662 e ec_h0)

private theorem ec99905_9176_1_664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) ec99905_9176_1_23 ec99905_9176_1_410 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9176_1_51 ec99905_9176_1_23) (Nat.add ec99905_9176_1_402 ec99905_9176_1_410) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_600 e ec99905_9176_1_51 ec99905_9176_1_23 ec99905_9176_1_402 ec99905_9176_1_410 (ec99905_9176_1_657 e)

private theorem ec99905_9176_1_665 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_415 e) (Nat.add ec99905_9176_1_234 ec99905_9176_1_185) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_663 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_9176_1_415 e) ec99905_9176_1_143 Bool.true (nat_lit 1288284029321212) (ec99905_9176_1_419 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9176_1_52 (nat_lit 0) ec99905_9176_1_106 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_9176_1_415 e)) (ec99905_9176_1_562 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec99905_9176_1_666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9176_1_51 ec99905_9176_1_23) ec99905_9176_1_507 → @Eq Real ec99905_9176_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9176_1_51 ec99905_9176_1_23) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_394 ec99905_9176_1_507) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_599 e ec99905_9176_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9176_1_51 ec99905_9176_1_23) ec99905_9176_1_394 ec99905_9176_1_507 (ec99905_9176_1_660 e)

private theorem ec99905_9176_1_667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) ec99905_9176_1_246 (ec99905_9176_1_565 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_596 e ec99905_9176_1_246 (ec99905_9176_1_36 e) (ec99905_9176_1_565 e) (ec99905_9176_1_659 e)

private theorem ec99905_9176_1_668 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9176_1_36 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_323 ec99905_9176_1_246) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_594 e ec99905_9176_1_246 (ec99905_9176_1_36 e) (ec99905_9176_1_565 e) (ec99905_9176_1_659 e)

private theorem ec99905_9176_1_669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (ec99905_9176_1_36 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_323 ec99905_9176_1_246) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_592 e ec99905_9176_1_246 (ec99905_9176_1_36 e) (ec99905_9176_1_565 e) (ec99905_9176_1_659 e)

private theorem ec99905_9176_1_670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_415 e) (Nat.add ec99905_9176_1_253 ec99905_9176_1_303) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_422 e ec99905_9176_1_253 ec99905_9176_1_303 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_9176_1_415 e) ec99905_9176_1_215 ec99905_9176_1_83 ec99905_9176_1_182 ec99905_9176_1_145 (ec99905_9176_1_414 e ec99905_9176_1_41 ec99905_9176_1_215 (ec99905_9176_1_330 e) (ec99905_9176_1_416 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_9176_1_415 e) ec99905_9176_1_52 ec99905_9176_1_106 (nat_lit 3) (ec99905_9176_1_562 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec99905_9176_1_215 ec99905_9176_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_9176_1_215 ec99905_9176_1_52 Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 3))))) (ec99905_9176_1_665 e ec_h0)

private theorem ec99905_9176_1_671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_283 e) (ec99905_9176_1_363 e)) (Nat.add ec99905_9176_1_423 ec99905_9176_1_425) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_629 e (ec99905_9176_1_616 e)

private theorem ec99905_9176_1_672 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec99905_9176_1_215 (ec99905_9176_1_290 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5153136117284872) ec99905_9176_1_64 (ec99905_9176_1_396 e) (Nat.add ec99905_9176_1_253 ec99905_9176_1_303) ec99905_9176_1_215 (ec99905_9176_1_290 e) (ec99905_9176_1_99 ec99905_9176_1_41) (ec99905_9176_1_79 ec99905_9176_1_11) (ec99905_9176_1_413 e ec99905_9176_1_41 ec99905_9176_1_215 (ec99905_9176_1_330 e) (ec99905_9176_1_416 e)) (ec99905_9176_1_414 e ec99905_9176_1_11 (ec99905_9176_1_290 e) ec99905_9176_1_134 (ec99905_9176_1_534 e)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec99905_9176_1_670 e ec_h0)

private theorem ec99905_9176_1_673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) ec99905_9176_1_231 (ec99905_9176_1_557 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_596 e ec99905_9176_1_231 (ec99905_9176_1_249 e) (ec99905_9176_1_557 e) (ec99905_9176_1_667 e)

private theorem ec99905_9176_1_674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (ec99905_9176_1_249 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_323 ec99905_9176_1_231) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_592 e ec99905_9176_1_231 (ec99905_9176_1_249 e) (ec99905_9176_1_557 e) (ec99905_9176_1_667 e)

private theorem ec99905_9176_1_675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9176_1_249 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_323 ec99905_9176_1_231) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_594 e ec99905_9176_1_231 (ec99905_9176_1_249 e) (ec99905_9176_1_557 e) (ec99905_9176_1_667 e)

private theorem ec99905_9176_1_676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_487 e) (Nat.add ec99905_9176_1_175 ec99905_9176_1_144) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_9176_1_487 e) ec99905_9176_1_215 (ec99905_9176_1_290 e) ec99905_9176_1_175 ec99905_9176_1_144 (ec99905_9176_1_492 e ec99905_9176_1_34 ec99905_9176_1_215 (ec99905_9176_1_461 e) (ec99905_9176_1_490 e)) (ec99905_9176_1_575 e) (ec99905_9176_1_672 e ec_h0)

private theorem ec99905_9176_1_677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9176_1_36 e)) ec99905_9176_1_393 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_249 e) (ec99905_9176_1_36 e))) (Nat.add ec99905_9176_1_390 ec99905_9176_1_393) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_9176_1_595 e) (ec99905_9176_1_249 e) (ec99905_9176_1_36 e) ec99905_9176_1_390 ec99905_9176_1_393 (ec99905_9176_1_675 e)

private theorem ec99905_9176_1_678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) ec99905_9176_1_222 (ec99905_9176_1_555 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_596 e ec99905_9176_1_222 (ec99905_9176_1_124 e) (ec99905_9176_1_555 e) (ec99905_9176_1_673 e)

private theorem ec99905_9176_1_679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (ec99905_9176_1_124 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_323 ec99905_9176_1_222) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_592 e ec99905_9176_1_222 (ec99905_9176_1_124 e) (ec99905_9176_1_555 e) (ec99905_9176_1_673 e)

private theorem ec99905_9176_1_680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9176_1_124 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_323 ec99905_9176_1_222) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_594 e ec99905_9176_1_222 (ec99905_9176_1_124 e) (ec99905_9176_1_555 e) (ec99905_9176_1_673 e)

private theorem ec99905_9176_1_681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) ec99905_9176_1_26 ec99905_9176_1_395 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_124 e) ec99905_9176_1_26) (Nat.add ec99905_9176_1_388 ec99905_9176_1_395) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_600 e (ec99905_9176_1_124 e) ec99905_9176_1_26 ec99905_9176_1_388 ec99905_9176_1_395 (ec99905_9176_1_679 e)

private theorem ec99905_9176_1_682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (ec99905_9176_1_75 e) ec99905_9176_1_429 → @LE.le Real Real.instLE (ec99905_9176_1_124 e) (ec99905_9176_1_75 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_387 ec99905_9176_1_429) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_597 e (ec99905_9176_1_124 e) (ec99905_9176_1_75 e) ec99905_9176_1_387 ec99905_9176_1_429 (ec99905_9176_1_680 e)

private theorem ec99905_9176_1_683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9176_1_296 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_323 ec99905_9176_1_217) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_594 e ec99905_9176_1_217 (ec99905_9176_1_296 e) (ec99905_9176_1_549 e) (ec99905_9176_1_678 e)

private theorem ec99905_9176_1_684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) ec99905_9176_1_217 (ec99905_9176_1_549 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_596 e ec99905_9176_1_217 (ec99905_9176_1_296 e) (ec99905_9176_1_549 e) (ec99905_9176_1_678 e)

private theorem ec99905_9176_1_685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (ec99905_9176_1_296 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_323 ec99905_9176_1_217) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_592 e ec99905_9176_1_217 (ec99905_9176_1_296 e) (ec99905_9176_1_549 e) (ec99905_9176_1_678 e)

private theorem ec99905_9176_1_686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_487 e) (Nat.add ec99905_9176_1_297 ec99905_9176_1_251) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_9176_1_487 e) ec99905_9176_1_297 ec99905_9176_1_251 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_9176_1_487 e) (ec99905_9176_1_358 e) (ec99905_9176_1_291 e ec99905_9176_1_215) ec99905_9176_1_119 ec99905_9176_1_250 (ec99905_9176_1_492 e (nat_lit 1) (ec99905_9176_1_358 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_9176_1_577 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_9176_1_487 e) (ec99905_9176_1_290 e) ec99905_9176_1_215 ec99905_9176_1_144 ec99905_9176_1_171 (ec99905_9176_1_575 e) (ec99905_9176_1_488 e ec99905_9176_1_34 ec99905_9176_1_215 (ec99905_9176_1_461 e) (ec99905_9176_1_490 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_9176_1_290 e) ec99905_9176_1_215)) (ec99905_9176_1_676 e ec_h0)

private theorem ec99905_9176_1_687 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (ec99905_9176_1_453 e) ec99905_9176_1_399 → @LT.lt Real Real.instLT (ec99905_9176_1_296 e) (ec99905_9176_1_453 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_384 ec99905_9176_1_399) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_601 e (ec99905_9176_1_296 e) (ec99905_9176_1_453 e) ec99905_9176_1_384 ec99905_9176_1_399 (ec99905_9176_1_683 e)

private theorem ec99905_9176_1_688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9176_1_236 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_323 ec99905_9176_1_201) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_594 e ec99905_9176_1_201 (ec99905_9176_1_236 e) (ec99905_9176_1_544 e) (ec99905_9176_1_684 e)

private theorem ec99905_9176_1_689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) ec99905_9176_1_201 (ec99905_9176_1_544 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_596 e ec99905_9176_1_201 (ec99905_9176_1_236 e) (ec99905_9176_1_544 e) (ec99905_9176_1_684 e)

private theorem ec99905_9176_1_690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (ec99905_9176_1_236 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_323 ec99905_9176_1_201) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_592 e ec99905_9176_1_201 (ec99905_9176_1_236 e) (ec99905_9176_1_544 e) (ec99905_9176_1_684 e)

private theorem ec99905_9176_1_691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec99905_9176_1_358 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_9176_1_290 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec99905_9176_1_70 (ec99905_9176_1_480 e) (Nat.add ec99905_9176_1_297 ec99905_9176_1_251) (ec99905_9176_1_358 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_9176_1_290 e)) (ec99905_9176_1_100 (nat_lit 1)) (Nat.mul (nat_lit 2) ec99905_9176_1_150) (ec99905_9176_1_488 e (nat_lit 1) (ec99905_9176_1_358 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_9176_1_577 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_9176_1_487 e) (ec99905_9176_1_290 e) ec99905_9176_1_150 (nat_lit 2) (ec99905_9176_1_492 e ec99905_9176_1_6 (ec99905_9176_1_290 e) (ec99905_9176_1_368 e) (ec99905_9176_1_556 e))) (nat_lit 0) ((by decide +kernel)) Bool.false (ec99905_9176_1_686 e ec_h0)

private theorem ec99905_9176_1_692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) ec99905_9176_1_73 ec99905_9176_1_335 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_236 e) ec99905_9176_1_73) (Nat.add ec99905_9176_1_371 ec99905_9176_1_335) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_600 e (ec99905_9176_1_236 e) ec99905_9176_1_73 ec99905_9176_1_371 ec99905_9176_1_335 (ec99905_9176_1_690 e)

private theorem ec99905_9176_1_693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (ec99905_9176_1_257 e) ec99905_9176_1_365 → @Eq Real (ec99905_9176_1_257 e) (ec99905_9176_1_236 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_377 ec99905_9176_1_365) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_604 e (ec99905_9176_1_236 e) (ec99905_9176_1_257 e) ec99905_9176_1_377 ec99905_9176_1_365 (ec99905_9176_1_688 e)

private theorem ec99905_9176_1_694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (ec99905_9176_1_257 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_323 ec99905_9176_1_186) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_592 e ec99905_9176_1_186 (ec99905_9176_1_257 e) (ec99905_9176_1_535 e) (ec99905_9176_1_689 e)

private theorem ec99905_9176_1_695 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9176_1_257 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_323 ec99905_9176_1_186) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_594 e ec99905_9176_1_186 (ec99905_9176_1_257 e) (ec99905_9176_1_535 e) (ec99905_9176_1_689 e)

private theorem ec99905_9176_1_696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) ec99905_9176_1_186 (ec99905_9176_1_535 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_596 e ec99905_9176_1_186 (ec99905_9176_1_257 e) (ec99905_9176_1_535 e) (ec99905_9176_1_689 e)

private theorem ec99905_9176_1_697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9176_1_249 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_9176_1_88 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_437 ec99905_9176_1_389) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_604 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_9176_1_88 e)) (ec99905_9176_1_249 e) ec99905_9176_1_437 ec99905_9176_1_389 (ec99905_9176_1_605 e (ec99905_9176_1_88 e) ec99905_9176_1_433 (nat_lit 10) (ec99905_9176_1_594 e ec99905_9176_1_319 (ec99905_9176_1_88 e) (ec99905_9176_1_589 e) (ec99905_9176_1_593 e))) (ec99905_9176_1_674 e)

private theorem ec99905_9176_1_698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_437 ec99905_9176_1_389) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_697 e (ec99905_9176_1_200 e).2.1

private theorem ec99905_9176_1_699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_9176_1_510) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_602 e ec99905_9176_1_510 Bool.false (nat_lit 65535999) (ec99905_9176_1_698 e)

private theorem ec99905_9176_1_700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (ec99905_9176_1_88 e) ec99905_9176_1_434 → @LE.le Real Real.instLE (ec99905_9176_1_257 e) (ec99905_9176_1_88 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_366 ec99905_9176_1_434) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_597 e (ec99905_9176_1_257 e) (ec99905_9176_1_88 e) ec99905_9176_1_366 ec99905_9176_1_434 (ec99905_9176_1_695 e)

private theorem ec99905_9176_1_701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (ec99905_9176_1_247 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_323 ec99905_9176_1_181) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_592 e ec99905_9176_1_181 (ec99905_9176_1_247 e) (ec99905_9176_1_525 e) (ec99905_9176_1_696 e)

private theorem ec99905_9176_1_702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) ec99905_9176_1_181 (ec99905_9176_1_525 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_596 e ec99905_9176_1_181 (ec99905_9176_1_247 e) (ec99905_9176_1_525 e) (ec99905_9176_1_696 e)

private theorem ec99905_9176_1_703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9176_1_247 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_323 ec99905_9176_1_181) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_594 e ec99905_9176_1_181 (ec99905_9176_1_247 e) (ec99905_9176_1_525 e) (ec99905_9176_1_696 e)

private theorem ec99905_9176_1_704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9176_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_9176_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_408 ec99905_9176_1_420) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_646 e (ec99905_9176_1_635 e)

private theorem ec99905_9176_1_705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_408 ec99905_9176_1_420) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_704 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) ((by decide +kernel)))

private theorem ec99905_9176_1_706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_9176_1_124 e) (ec99905_9176_1_75 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_387 ec99905_9176_1_429) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_682 e (ec99905_9176_1_592 e ec99905_9176_1_313 (ec99905_9176_1_75 e) (ec99905_9176_1_587 e) (ec99905_9176_1_612 e))

private theorem ec99905_9176_1_707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_387 ec99905_9176_1_429) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_706 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_9176_1_96 e) (ec99905_9176_1_50 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec99905_9176_1_35 e) (ec99905_9176_1_8 e) (ec99905_9176_1_28 e ec_h0).2) (ec99905_9176_1_386 e ec_h0))

private theorem ec99905_9176_1_708 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) ec99905_9176_1_138 (ec99905_9176_1_505 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_596 e ec99905_9176_1_138 (ec99905_9176_1_302 e) (ec99905_9176_1_505 e) (ec99905_9176_1_702 e)

private theorem ec99905_9176_1_709 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (ec99905_9176_1_302 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_323 ec99905_9176_1_138) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_592 e ec99905_9176_1_138 (ec99905_9176_1_302 e) (ec99905_9176_1_505 e) (ec99905_9176_1_702 e)

private theorem ec99905_9176_1_710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9176_1_302 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_323 ec99905_9176_1_138) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_594 e ec99905_9176_1_138 (ec99905_9176_1_302 e) (ec99905_9176_1_505 e) (ec99905_9176_1_702 e)

private theorem ec99905_9176_1_711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_124 e) ec99905_9176_1_26) ec99905_9176_1_497 → @Eq Real (ec99905_9176_1_247 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_124 e) ec99905_9176_1_26) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_364 ec99905_9176_1_497) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_599 e (ec99905_9176_1_247 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_124 e) ec99905_9176_1_26) ec99905_9176_1_364 ec99905_9176_1_497 (ec99905_9176_1_703 e)

private theorem ec99905_9176_1_712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) ec99905_9176_1_545 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_512 ec99905_9176_1_545) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_598 e ec99905_9176_1_512 ec99905_9176_1_545 Bool.false Bool.false (ec99905_9176_1_699 e)

private theorem ec99905_9176_1_713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_9176_1_511) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_602 e ec99905_9176_1_511 Bool.false (nat_lit 65535999) (ec99905_9176_1_705 e)

private theorem ec99905_9176_1_714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_9176_1_508) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_602 e ec99905_9176_1_508 Bool.false (nat_lit 65535999) (ec99905_9176_1_707 e ec_h0)

private theorem ec99905_9176_1_715 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) ec99905_9176_1_110 (ec99905_9176_1_478 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_596 e ec99905_9176_1_110 (ec99905_9176_1_245 e) (ec99905_9176_1_478 e) (ec99905_9176_1_708 e)

private theorem ec99905_9176_1_716 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (ec99905_9176_1_245 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_323 ec99905_9176_1_110) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_592 e ec99905_9176_1_110 (ec99905_9176_1_245 e) (ec99905_9176_1_478 e) (ec99905_9176_1_708 e)

private theorem ec99905_9176_1_717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9176_1_245 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_323 ec99905_9176_1_110) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_594 e ec99905_9176_1_110 (ec99905_9176_1_245 e) (ec99905_9176_1_478 e) (ec99905_9176_1_708 e)

private theorem ec99905_9176_1_718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_88 e) (ec99905_9176_1_247 e)) ec99905_9176_1_501 → @Eq Real (ec99905_9176_1_302 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_88 e) (ec99905_9176_1_247 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_359 ec99905_9176_1_501) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_599 e (ec99905_9176_1_302 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_88 e) (ec99905_9176_1_247 e)) ec99905_9176_1_359 ec99905_9176_1_501 (ec99905_9176_1_710 e)

private theorem ec99905_9176_1_719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_9176_1_257 e) (ec99905_9176_1_88 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_366 ec99905_9176_1_434) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_700 e (ec99905_9176_1_611 e)

private theorem ec99905_9176_1_720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) ec99905_9176_1_546 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_513 ec99905_9176_1_546) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_598 e ec99905_9176_1_513 ec99905_9176_1_546 Bool.false Bool.false (ec99905_9176_1_713 e)

private theorem ec99905_9176_1_721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_366 ec99905_9176_1_434) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_719 e (ec99905_9176_1_361 e ec_h0)

private theorem ec99905_9176_1_722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (ec99905_9176_1_294 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_323 ec99905_9176_1_71) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_592 e ec99905_9176_1_71 (ec99905_9176_1_294 e) (ec99905_9176_1_401 e) (ec99905_9176_1_715 e)

private theorem ec99905_9176_1_723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) ec99905_9176_1_71 (ec99905_9176_1_401 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_596 e ec99905_9176_1_71 (ec99905_9176_1_294 e) (ec99905_9176_1_401 e) (ec99905_9176_1_715 e)

private theorem ec99905_9176_1_724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9176_1_294 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_323 ec99905_9176_1_71) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_594 e ec99905_9176_1_71 (ec99905_9176_1_294 e) (ec99905_9176_1_401 e) (ec99905_9176_1_715 e)

private theorem ec99905_9176_1_725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (ec99905_9176_1_36 e) ec99905_9176_1_392 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_245 e) (ec99905_9176_1_36 e)) (Nat.add ec99905_9176_1_356 ec99905_9176_1_392) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_600 e (ec99905_9176_1_245 e) (ec99905_9176_1_36 e) ec99905_9176_1_356 ec99905_9176_1_392 (ec99905_9176_1_716 e)

private theorem ec99905_9176_1_726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (ec99905_9176_1_126 e) ec99905_9176_1_438 → @Eq Real (ec99905_9176_1_245 e) (ec99905_9176_1_126 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_355 ec99905_9176_1_438) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_599 e (ec99905_9176_1_245 e) (ec99905_9176_1_126 e) ec99905_9176_1_355 ec99905_9176_1_438 (ec99905_9176_1_717 e)

private theorem ec99905_9176_1_727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) ec99905_9176_1_530 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_509 ec99905_9176_1_530) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_598 e ec99905_9176_1_509 ec99905_9176_1_530 Bool.false Bool.false (ec99905_9176_1_714 e ec_h0)

private theorem ec99905_9176_1_728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.mul (Nat.succ (nat_lit 393215999)) ec99905_9176_1_504) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_602 e ec99905_9176_1_504 Bool.false (nat_lit 393215999) (ec99905_9176_1_721 e ec_h0)

private theorem ec99905_9176_1_729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_88 e) (ec99905_9176_1_247 e)) (Nat.add ec99905_9176_1_434 ec99905_9176_1_362) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_600 e (ec99905_9176_1_88 e) (ec99905_9176_1_247 e) ec99905_9176_1_434 ec99905_9176_1_362 (ec99905_9176_1_611 e) (ec99905_9176_1_701 e)

private theorem ec99905_9176_1_730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) ec99905_9176_1_46 (ec99905_9176_1_341 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_596 e ec99905_9176_1_46 ec99905_9176_1_224 (ec99905_9176_1_341 e) (ec99905_9176_1_723 e)

private theorem ec99905_9176_1_731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9176_1_224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_323 ec99905_9176_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_594 e ec99905_9176_1_46 ec99905_9176_1_224 (ec99905_9176_1_341 e) (ec99905_9176_1_723 e)

private theorem ec99905_9176_1_732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) ec99905_9176_1_224 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_323 ec99905_9176_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_592 e ec99905_9176_1_46 ec99905_9176_1_224 (ec99905_9176_1_341 e) (ec99905_9176_1_723 e)

private theorem ec99905_9176_1_733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) ec99905_9176_1_233 ec99905_9176_1_348 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_294 e) ec99905_9176_1_233) (Nat.add ec99905_9176_1_351 ec99905_9176_1_348) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_600 e (ec99905_9176_1_294 e) ec99905_9176_1_233 ec99905_9176_1_351 ec99905_9176_1_348 (ec99905_9176_1_722 e)

private theorem ec99905_9176_1_734 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (ec99905_9176_1_280 e) ec99905_9176_1_482 → @Eq Real (ec99905_9176_1_294 e) (ec99905_9176_1_280 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_352 ec99905_9176_1_482) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_599 e (ec99905_9176_1_294 e) (ec99905_9176_1_280 e) ec99905_9176_1_352 ec99905_9176_1_482 (ec99905_9176_1_724 e)

private theorem ec99905_9176_1_735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9176_1_51 ec99905_9176_1_23) (Nat.add ec99905_9176_1_402 ec99905_9176_1_410) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_664 e (ec99905_9176_1_639 e)

private theorem ec99905_9176_1_736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) ec99905_9176_1_16 ec99905_9176_1_129 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_596 e ec99905_9176_1_16 (ec99905_9176_1_295 e) ec99905_9176_1_129 (ec99905_9176_1_730 e)

private theorem ec99905_9176_1_737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (ec99905_9176_1_295 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_323 ec99905_9176_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_592 e ec99905_9176_1_16 (ec99905_9176_1_295 e) ec99905_9176_1_129 (ec99905_9176_1_730 e)

private theorem ec99905_9176_1_738 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9176_1_295 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_323 ec99905_9176_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_594 e ec99905_9176_1_16 (ec99905_9176_1_295 e) ec99905_9176_1_129 (ec99905_9176_1_730 e)

private theorem ec99905_9176_1_739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9176_1_224) (Nat.mul (nat_lit 595) ec99905_9176_1_345) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_607 e (nat_lit 595) (ec99905_9176_1_732 e)

private theorem ec99905_9176_1_740 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9176_1_224)) (Nat.mul (nat_lit 100) ec99905_9176_1_344) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_605 e ec99905_9176_1_224 ec99905_9176_1_344 (nat_lit 100) (ec99905_9176_1_731 e)

private theorem ec99905_9176_1_741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_9176_1_224) (Nat.mul (nat_lit 1) ec99905_9176_1_345) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_607 e (nat_lit 1) (ec99905_9176_1_732 e)

private theorem ec99905_9176_1_742 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) ec99905_9176_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_323 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_592 e (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29014219596964123911387463680)) (ec99905_9176_1_736 e)

private theorem ec99905_9176_1_743 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9176_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_323 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_594 e (nat_lit 1) ec99905_9176_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29014219596964123911387463680)) (ec99905_9176_1_736 e)

private theorem ec99905_9176_1_744 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) ec99905_9176_1_92 ec99905_9176_1_334 → @LT.lt Real Real.instLT ec99905_9176_1_237 ec99905_9176_1_92 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_350 ec99905_9176_1_334) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_601 e ec99905_9176_1_237 ec99905_9176_1_92 ec99905_9176_1_350 ec99905_9176_1_334 (ec99905_9176_1_740 e)

private theorem ec99905_9176_1_745 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (ec99905_9176_1_302 e) ec99905_9176_1_357 → @Eq Real (ec99905_9176_1_295 e) (ec99905_9176_1_302 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_338 ec99905_9176_1_357) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_599 e (ec99905_9176_1_295 e) (ec99905_9176_1_302 e) ec99905_9176_1_338 ec99905_9176_1_357 (ec99905_9176_1_738 e)

private theorem ec99905_9176_1_746 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9176_1_245 e) (ec99905_9176_1_126 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_355 ec99905_9176_1_438) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_726 e (ec99905_9176_1_603 e (ec99905_9176_1_88 e) ec99905_9176_1_434 (nat_lit 3) (ec99905_9176_1_611 e))

private theorem ec99905_9176_1_747 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_355 ec99905_9176_1_438) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_746 e (ec99905_9176_1_209 e)

private theorem ec99905_9176_1_748 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_9176_1_52) (Nat.mul (nat_lit 1048576) ec99905_9176_1_332) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_606 e (nat_lit 1048576) (ec99905_9176_1_742 e)

private theorem ec99905_9176_1_749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9176_1_52) (Nat.mul (nat_lit 70) ec99905_9176_1_332) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_606 e (nat_lit 70) (ec99905_9176_1_742 e)

private theorem ec99905_9176_1_750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_9176_1_52)) (Nat.mul (nat_lit 18446744073709551616) ec99905_9176_1_331) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_605 e ec99905_9176_1_52 ec99905_9176_1_331 (nat_lit 18446744073709551616) (ec99905_9176_1_743 e)

private theorem ec99905_9176_1_751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9176_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add (nat_lit 0) ec99905_9176_1_332) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_601 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9176_1_52 (nat_lit 0) ec99905_9176_1_332 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_9176_1_595 e)) (ec99905_9176_1_742 e)

private theorem ec99905_9176_1_752 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add (nat_lit 0) ec99905_9176_1_332) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_751 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_9176_1_753 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_9176_1_500) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_602 e ec99905_9176_1_500 Bool.false (nat_lit 65535999) (ec99905_9176_1_747 e)

private theorem ec99905_9176_1_754 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (ec99905_9176_1_236 e) ec99905_9176_1_371 → @LT.lt Real Real.instLT ec99905_9176_1_77 (ec99905_9176_1_236 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_336 ec99905_9176_1_371) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_601 e ec99905_9176_1_77 (ec99905_9176_1_236 e) ec99905_9176_1_336 ec99905_9176_1_371 (ec99905_9176_1_750 e)

private theorem ec99905_9176_1_755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9176_1_453 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_283 e) (ec99905_9176_1_363 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_400 ec99905_9176_1_514) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_652 e (ec99905_9176_1_671 e)

private theorem ec99905_9176_1_756 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.mul (Nat.succ (nat_lit 7253554899241030974129707007)) ec99905_9176_1_339) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_602 e ec99905_9176_1_339 Bool.true (nat_lit 7253554899241030974129707007) (ec99905_9176_1_752 e)

private theorem ec99905_9176_1_757 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_9176_1_296 e) (ec99905_9176_1_453 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_384 ec99905_9176_1_399) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_687 e (ec99905_9176_1_648 e)

private theorem ec99905_9176_1_758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_124 e) ec99905_9176_1_26) (Nat.add ec99905_9176_1_388 ec99905_9176_1_395) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_681 e (ec99905_9176_1_661 e)

private theorem ec99905_9176_1_759 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_249 e) (ec99905_9176_1_36 e))) (Nat.add ec99905_9176_1_390 ec99905_9176_1_393) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_677 e (ec99905_9176_1_668 e)

private theorem ec99905_9176_1_760 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (ec99905_9176_1_296 e) ec99905_9176_1_385 → @Eq Real (ec99905_9176_1_296 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_249 e) (ec99905_9176_1_36 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_496 ec99905_9176_1_385) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_604 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_249 e) (ec99905_9176_1_36 e)) (ec99905_9176_1_296 e) ec99905_9176_1_496 ec99905_9176_1_385 (ec99905_9176_1_759 e)

private theorem ec99905_9176_1_761 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9176_1_283 e) (ec99905_9176_1_295 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_421 ec99905_9176_1_342) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_628 e (ec99905_9176_1_737 e)

private theorem ec99905_9176_1_762 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_421 ec99905_9176_1_342) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_761 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_9176_1_273 e) (ec99905_9176_1_285 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec99905_9176_1_203 e) (ec99905_9176_1_1 e)))

private theorem ec99905_9176_1_763 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_9176_1_489) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_602 e ec99905_9176_1_489 Bool.false (nat_lit 65535999) (ec99905_9176_1_762 e)

private theorem ec99905_9176_1_764 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) ec99905_9176_1_502 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_493 ec99905_9176_1_502) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_598 e ec99905_9176_1_493 ec99905_9176_1_502 Bool.false Bool.false (ec99905_9176_1_763 e)

private theorem ec99905_9176_1_765 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_9176_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9176_1_224) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_418 ec99905_9176_1_349) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_642 e (ec99905_9176_1_739 e)

private theorem ec99905_9176_1_766 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_418 ec99905_9176_1_349) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_765 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_9176_1_767 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.mul (Nat.succ (nat_lit 511999)) ec99905_9176_1_494) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_602 e ec99905_9176_1_494 Bool.false (nat_lit 511999) (ec99905_9176_1_766 e)

private theorem ec99905_9176_1_768 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) ec99905_9176_1_506 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_495 ec99905_9176_1_506) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_598 e ec99905_9176_1_495 ec99905_9176_1_506 Bool.false Bool.false (ec99905_9176_1_767 e)

private theorem ec99905_9176_1_769 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9176_1_22 ec99905_9176_1_224 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_397 ec99905_9176_1_345) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_658 e (ec99905_9176_1_732 e)

private theorem ec99905_9176_1_770 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_397 ec99905_9176_1_345) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_769 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec99905_9176_1_771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_245 e) (ec99905_9176_1_36 e)) (Nat.add ec99905_9176_1_356 ec99905_9176_1_392) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_725 e (ec99905_9176_1_669 e)

private theorem ec99905_9176_1_772 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.mul (Nat.succ (nat_lit 196607999)) ec99905_9176_1_483) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_602 e ec99905_9176_1_483 Bool.false (nat_lit 196607999) (ec99905_9176_1_770 e)

private theorem ec99905_9176_1_773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9176_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9176_1_51 ec99905_9176_1_23) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_394 ec99905_9176_1_507) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_666 e (ec99905_9176_1_735 e)

private theorem ec99905_9176_1_774 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_394 ec99905_9176_1_507) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_773 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 200) (nat_lit 3) (nat_lit 2) (nat_lit 25) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec99905_9176_1_775 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9176_1_257 e) (ec99905_9176_1_236 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_377 ec99905_9176_1_365) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_693 e (ec99905_9176_1_694 e)

private theorem ec99905_9176_1_776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_377 ec99905_9176_1_365) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_775 e (ec99905_9176_1_242 e)

private theorem ec99905_9176_1_777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_9176_1_532) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_602 e ec99905_9176_1_532 Bool.false (nat_lit 65535999) (ec99905_9176_1_774 e)

private theorem ec99905_9176_1_778 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.mul (Nat.succ (nat_lit 393215999)) ec99905_9176_1_481) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_602 e ec99905_9176_1_481 Bool.false (nat_lit 393215999) (ec99905_9176_1_776 e)

private theorem ec99905_9176_1_779 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) ec99905_9176_1_485 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_533 ec99905_9176_1_485) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_598 e ec99905_9176_1_533 ec99905_9176_1_485 Bool.false Bool.false (ec99905_9176_1_777 e)

private theorem ec99905_9176_1_780 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) ec99905_9176_1_518 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_484 ec99905_9176_1_518) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_598 e ec99905_9176_1_484 ec99905_9176_1_518 Bool.false Bool.false (ec99905_9176_1_778 e)

private theorem ec99905_9176_1_781 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_236 e) ec99905_9176_1_73) (Nat.add ec99905_9176_1_371 ec99905_9176_1_335) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_692 e (ec99905_9176_1_748 e)

private theorem ec99905_9176_1_782 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_9176_1_77 (ec99905_9176_1_236 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_336 ec99905_9176_1_371) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_754 e (ec99905_9176_1_690 e)

private theorem ec99905_9176_1_783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9176_1_302 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_88 e) (ec99905_9176_1_247 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_359 ec99905_9176_1_501) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_718 e (ec99905_9176_1_729 e)

private theorem ec99905_9176_1_784 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_359 ec99905_9176_1_501) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_783 e ((ec99905_9176_1_281 e).2.2.2.2.2.2.2.2.2.2.1 ((ec99905_9176_1_281 e).1 (ec99905_9176_1_360 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 804) ec99905_9176_1_32 (ec99905_9176_1_310 e) (Nat.add ec99905_9176_1_184 ec99905_9176_1_213) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9176_1_227 e) (nat_lit 0) (ec99905_9176_1_55 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_9176_1_329 e)) (ec99905_9176_1_326 e (nat_lit 1) (ec99905_9176_1_227 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec99905_9176_1_486 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_9176_1_329 e) ec99905_9176_1_184 ec99905_9176_1_213 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_9176_1_329 e) ec99905_9176_1_147 Bool.true (nat_lit 199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_9176_1_329 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9176_1_96 e) (nat_lit 0) ec99905_9176_1_112 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_9176_1_329 e)) (ec99905_9176_1_325 e ec99905_9176_1_4 (ec99905_9176_1_96 e) (ec99905_9176_1_267 e) (ec99905_9176_1_328 e)) (ec99905_9176_1_386 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_9176_1_329 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec99905_9176_1_96 e)) (ec99905_9176_1_227 e) ec99905_9176_1_141 ec99905_9176_1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_9176_1_329 e) (ec99905_9176_1_96 e) ec99905_9176_1_115 (nat_lit 200) (ec99905_9176_1_326 e ec99905_9176_1_4 (ec99905_9176_1_96 e) (ec99905_9176_1_267 e) (ec99905_9176_1_328 e))) (ec99905_9176_1_325 e (nat_lit 1) (ec99905_9176_1_227 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec99905_9176_1_486 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_9176_1_227 e) (ec99905_9176_1_96 e) Bool.false (nat_lit 200) (nat_lit 0) (ec99905_9176_1_255 e)))))))

private theorem ec99905_9176_1_785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9176_1_295 e) (ec99905_9176_1_302 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_338 ec99905_9176_1_357) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_745 e (ec99905_9176_1_709 e)

private theorem ec99905_9176_1_786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_338 ec99905_9176_1_357) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_785 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_9176_1_285 e) (ec99905_9176_1_299 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_9176_1_53 e) (ec99905_9176_1_220 e) (ec99905_9176_1_227 e) (ec99905_9176_1_285 e) (ec99905_9176_1_299 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_9176_1_180 e (ec99905_9176_1_220 e)) (ec99905_9176_1_285 e) (ec99905_9176_1_321 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_9176_1_53 e) (ec99905_9176_1_220 e) (ec99905_9176_1_216 e) (ec99905_9176_1_288 e) (ec99905_9176_1_321 e) (ec99905_9176_1_60 e) (ec99905_9176_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_9176_1_53 e) ec99905_9176_1_52 (ec99905_9176_1_288 e) (ec99905_9176_1_288 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_9176_1_288 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_9176_1_220 e) (ec99905_9176_1_53 e) (ec99905_9176_1_288 e) (ec99905_9176_1_216 e) (ec99905_9176_1_321 e) (ec99905_9176_1_223 e) (ec99905_9176_1_60 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_9176_1_53 e) (ec99905_9176_1_288 e) ec99905_9176_1_52 (ec99905_9176_1_288 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_9176_1_288 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_9176_1_299 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec99905_9176_1_33 (ec99905_9176_1_35 e))))

private theorem ec99905_9176_1_787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_9176_1_528) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_602 e ec99905_9176_1_528 Bool.false (nat_lit 65535999) (ec99905_9176_1_784 e ec_h0)

private theorem ec99905_9176_1_788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_9176_1_470) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_602 e ec99905_9176_1_470 Bool.false (nat_lit 65535999) (ec99905_9176_1_786 e)

private theorem ec99905_9176_1_789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9176_1_595 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_294 e) ec99905_9176_1_233) (Nat.add ec99905_9176_1_351 ec99905_9176_1_348) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_733 e (ec99905_9176_1_741 e)

private theorem ec99905_9176_1_790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) ec99905_9176_1_553 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_472 ec99905_9176_1_553) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_598 e ec99905_9176_1_472 ec99905_9176_1_553 Bool.false Bool.false (ec99905_9176_1_788 e)

private theorem ec99905_9176_1_791 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9176_1_296 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_249 e) (ec99905_9176_1_36 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_496 ec99905_9176_1_385) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_760 e (ec99905_9176_1_685 e)

private theorem ec99905_9176_1_792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_496 ec99905_9176_1_385) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_791 e ((ec99905_9176_1_274 e).2.2.2.2.2.2.1 (ec99905_9176_1_477 e ec_h0))

private theorem ec99905_9176_1_793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_9176_1_527) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_602 e ec99905_9176_1_527 Bool.false (nat_lit 65535999) (ec99905_9176_1_792 e ec_h0)

private theorem ec99905_9176_1_794 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_9176_1_237 ec99905_9176_1_92 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_350 ec99905_9176_1_334) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_744 e (ec99905_9176_1_749 e)

private theorem ec99905_9176_1_795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_350 ec99905_9176_1_334) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_794 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec99905_9176_1_796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) ec99905_9176_1_537 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_529 ec99905_9176_1_537) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_598 e ec99905_9176_1_529 ec99905_9176_1_537 Bool.false Bool.false (ec99905_9176_1_793 e ec_h0)

private theorem ec99905_9176_1_797 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_484 ec99905_9176_1_518) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_780 e (ec99905_9176_1_647 e)

private theorem ec99905_9176_1_798 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_9176_1_262 e) (ec99905_9176_1_284 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_431 ec99905_9176_1_475) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_618 e (ec99905_9176_1_781 e)

private theorem ec99905_9176_1_799 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.mul (Nat.succ (nat_lit 5667839)) ec99905_9176_1_462) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_602 e ec99905_9176_1_462 Bool.true (nat_lit 5667839) (ec99905_9176_1_795 e)

private theorem ec99905_9176_1_800 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_431 ec99905_9176_1_475) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_798 e (ec99905_9176_1_308 e)

private theorem ec99905_9176_1_801 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9176_1_247 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_124 e) ec99905_9176_1_26) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_364 ec99905_9176_1_497) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_711 e (ec99905_9176_1_758 e)

private theorem ec99905_9176_1_802 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_364 ec99905_9176_1_497) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_801 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_9176_1_227 e) (ec99905_9176_1_96 e) Bool.false (nat_lit 200) (nat_lit 1) (ec99905_9176_1_255 e) ((by decide +kernel))).1 (ec99905_9176_1_386 e ec_h0))

private theorem ec99905_9176_1_803 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_336 ec99905_9176_1_371) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_782 e (ec99905_9176_1_623 e ec_h0)

private theorem ec99905_9176_1_804 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_9176_1_523) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_602 e ec99905_9176_1_523 Bool.false (nat_lit 65535999) (ec99905_9176_1_802 e ec_h0)

private theorem ec99905_9176_1_805 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) ec99905_9176_1_548 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_469 ec99905_9176_1_548) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_598 e ec99905_9176_1_469 ec99905_9176_1_548 Bool.true Bool.false (ec99905_9176_1_799 e)

private theorem ec99905_9176_1_806 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) ec99905_9176_1_554 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_524 ec99905_9176_1_554) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_598 e ec99905_9176_1_524 ec99905_9176_1_554 Bool.true Bool.false (ec99905_9176_1_800 e)

private theorem ec99905_9176_1_807 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.mul (Nat.succ (nat_lit 393215998)) ec99905_9176_1_474) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_602 e ec99905_9176_1_474 Bool.true (nat_lit 393215998) (ec99905_9176_1_803 e ec_h0)

private theorem ec99905_9176_1_808 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) ec99905_9176_1_564 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_526 ec99905_9176_1_564) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_598 e ec99905_9176_1_526 ec99905_9176_1_564 Bool.false Bool.false (ec99905_9176_1_804 e ec_h0)

private theorem ec99905_9176_1_809 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_9176_1_363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9176_1_294 e) ec99905_9176_1_233) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_426 ec99905_9176_1_471) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_624 e (ec99905_9176_1_789 e)

private theorem ec99905_9176_1_810 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_495 ec99905_9176_1_506) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_768 e (ec99905_9176_1_728 e ec_h0)

private theorem ec99905_9176_1_811 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9176_1_294 e) (ec99905_9176_1_280 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_352 ec99905_9176_1_482) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_734 e (ec99905_9176_1_771 e)

private theorem ec99905_9176_1_812 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_352 ec99905_9176_1_482) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_811 e (ec99905_9176_1_503 e ec_h0)

private theorem ec99905_9176_1_813 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_493 ec99905_9176_1_502) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_764 e (ec99905_9176_1_753 e)

private theorem ec99905_9176_1_814 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_9176_1_519) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_602 e ec99905_9176_1_519 Bool.false (nat_lit 65535999) (ec99905_9176_1_812 e ec_h0)

private theorem ec99905_9176_1_815 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) ec99905_9176_1_539 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_520 ec99905_9176_1_539) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_598 e ec99905_9176_1_520 ec99905_9176_1_539 Bool.false Bool.true (ec99905_9176_1_814 e ec_h0)

private theorem ec99905_9176_1_816 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_509 ec99905_9176_1_530) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_727 e ec_h0 (ec99905_9176_1_787 e ec_h0)

private theorem ec99905_9176_1_817 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_533 ec99905_9176_1_485) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_779 e (ec99905_9176_1_772 e)

private theorem ec99905_9176_1_818 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_513 ec99905_9176_1_546) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_720 e (ec99905_9176_1_810 e ec_h0)

private theorem ec99905_9176_1_819 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_512 ec99905_9176_1_545) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_712 e (ec99905_9176_1_813 e)

private theorem ec99905_9176_1_820 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) ec99905_9176_1_574 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_566 ec99905_9176_1_574) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_598 e ec99905_9176_1_566 ec99905_9176_1_574 Bool.false Bool.true (ec99905_9176_1_818 e ec_h0)

private theorem ec99905_9176_1_821 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) ec99905_9176_1_568 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_563 ec99905_9176_1_568) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_598 e ec99905_9176_1_563 ec99905_9176_1_568 Bool.false Bool.false (ec99905_9176_1_819 e)

private theorem ec99905_9176_1_822 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_469 ec99905_9176_1_548) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_805 e (ec99905_9176_1_797 e)

private theorem ec99905_9176_1_823 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_524 ec99905_9176_1_554) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_806 e (ec99905_9176_1_816 e ec_h0)

private theorem ec99905_9176_1_824 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_472 ec99905_9176_1_553) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_790 e (ec99905_9176_1_817 e)

private theorem ec99905_9176_1_825 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_566 ec99905_9176_1_574) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_820 e ec_h0 (ec99905_9176_1_823 e ec_h0)

private theorem ec99905_9176_1_826 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) ec99905_9176_1_591 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_588 ec99905_9176_1_591) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9176_1_598 e ec99905_9176_1_588 ec99905_9176_1_591 Bool.true Bool.true (ec99905_9176_1_825 e ec_h0)

private theorem ec99905_9176_1_827 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9176_1_595 e) (Nat.add ec99905_9176_1_563 ec99905_9176_1_568) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9176_1_821 e (ec99905_9176_1_824 e)

private theorem ec99905_9176_1_828 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec99905_9176_1_439 e) (ec99905_9176_1_287 e)) → @LT.lt Real Real.instLT (ec99905_9176_1_287 e) (ec99905_9176_1_439 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec99905_9176_1_439 e) (ec99905_9176_1_287 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec99905_9176_1_439 e) (ec99905_9176_1_287 e) h

private theorem ec99905_9176_1_829 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_9176_1_439 e) (ec99905_9176_1_287 e)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9176_1_439 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_9176_1_439 e) (ec99905_9176_1_287 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9176_1_287 e) (ec99905_9176_1_439 e) ((ec99905_9176_1_274 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_9176_1_53 e) ec99905_9176_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 5))).1 (ec99905_9176_1_225 e ec_h0)) (ec99905_9176_1_828 e h)

private theorem ec99905_9176_1_830 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_9176_1_439 e) (ec99905_9176_1_287 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_9176_1_439 e) (ec99905_9176_1_287 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 29014219596964123911387463680) ec99905_9176_1_323 (ec99905_9176_1_590 e) (Nat.add ec99905_9176_1_608 ec99905_9176_1_609) (ec99905_9176_1_598 e ec99905_9176_1_608 ec99905_9176_1_609 Bool.true Bool.true (ec99905_9176_1_598 e ec99905_9176_1_580 ec99905_9176_1_586 Bool.true Bool.false (ec99905_9176_1_598 e ec99905_9176_1_538 ec99905_9176_1_559 Bool.true Bool.true (ec99905_9176_1_598 e ec99905_9176_1_522 ec99905_9176_1_347 Bool.false Bool.true (ec99905_9176_1_602 e ec99905_9176_1_521 Bool.false (nat_lit 65535999) (ec99905_9176_1_809 e (ec99905_9176_1_42 (nat_lit 1) (ec99905_9176_1_358 e) (ec99905_9176_1_290 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_9176_1_358 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_9176_1_358 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_9176_1_439 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec99905_9176_1_436 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_9176_1_261 e)).1) (ec99905_9176_1_829 e ec_h0 h))) (ec99905_9176_1_691 e ec_h0)))) (ec99905_9176_1_756 e)) (ec99905_9176_1_822 e)) (ec99905_9176_1_827 e)) (ec99905_9176_1_826 e ec_h0 (ec99905_9176_1_598 e ec99905_9176_1_579 ec99905_9176_1_561 Bool.false Bool.true (ec99905_9176_1_808 e ec_h0 (ec99905_9176_1_796 e ec_h0 (ec99905_9176_1_602 e ec99905_9176_1_536 Bool.false (nat_lit 65535999) (ec99905_9176_1_755 e ((ec99905_9176_1_436 e).2.2.2.2.2.1 (ec99905_9176_1_829 e ec_h0 h)))))) (ec99905_9176_1_815 e ec_h0 (ec99905_9176_1_598 e ec99905_9176_1_499 ec99905_9176_1_476 Bool.true Bool.true (ec99905_9176_1_602 e ec99905_9176_1_498 Bool.true (nat_lit 65535999) (ec99905_9176_1_757 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec99905_9176_1_287 e) (ec99905_9176_1_439 e) (ec99905_9176_1_828 e h) (ec99905_9176_1_477 e ec_h0)))) (ec99905_9176_1_807 e ec_h0)))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma shift_le_oai : e.deg * (e.cap + 3) ≤ e.quota := by
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_9176_1_439 e) (ec99905_9176_1_287 e)) (ec99905_9176_1_830 e ec_h0)))

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.shift_le_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.shift_le_oai
