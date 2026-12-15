-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.s_le_ell
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:40:28.398385+00:00
-- url     : https://prove2.me/submissions/cfdda8b8-3c65-4788-be62-cc7d3cb8633d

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
import Theorems.hex_37.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe
import Theorems.hex_2c.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_add
import Theorems.hex_70.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist
import Theorems.hex_95.hex_f0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join
import Theorems.hex_bc.hex_78.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left
import Theorems.hex_92.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge
import Theorems.hex_67.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right
import Theorems.hex_87.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_scale
import Theorems.hex_64.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_single
import Theorems.hex_7c.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeL
import Theorems.hex_d3.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeR
import Theorems.hex_46.hex_87.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM
import Theorems.hex_92.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP
import Theorems.hex_4b.hex_2d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM
import Theorems.hex_de.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP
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
import Theorems.hex_39.hex_b6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken
import Theorems.hex_aa.hex_6f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2
import Theorems.hex_98.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct
import Theorems.hex_fc.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose
import Theorems.hex_dd.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left
import Theorems.hex_72.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_21.hex_b4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules
import Theorems.hex_73.hex_f9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_b6.hex_21.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_add
import Theorems.hex_29.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules
import Theorems.hex_f9.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_43.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven
import Theorems.hex_83.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules
import Theorems.hex_8e.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_pow_rules
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_28.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS
import Theorems.hex_7d.hex_26.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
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

private theorem ec99905_2041_1_14 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_2041_1_40 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2041_1_14 e ec_h0).2

private theorem ec99905_2041_1_43 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2041_1_40 e ec_h0).2

private theorem ec99905_2041_1_350 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel))

private theorem ec99905_2041_1_358 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_2041_1_460 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_88 (ec99905_2041_1_13 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec99905_2041_1_43 e ec_h0).1

private theorem ec99905_2041_1_608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LT.lt Real Real.instLT (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_547 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_547 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)

private theorem ec99905_2041_1_621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_547 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_547 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2041_1_608 e).2.2.2.2

private theorem ec99905_2041_1_1128 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec99905_2041_1_507 (ec99905_2041_1_1077 e)) (ec99905_2041_1_1077 e) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_2041_1_507 (ec99905_2041_1_1077 e) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec99905_2041_1_1225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_53 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e)

private theorem ec99905_2041_1_1226 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_53 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e)

private theorem ec99905_2041_1_1227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e) ec99905_2041_1_53 (ec99905_2041_1_1219 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e)

private theorem ec99905_2041_1_1272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_2041_1_1129 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) (ec99905_2041_1_1077 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_2041_1_1129 e) (ec99905_2041_1_1077 e) Bool.false (nat_lit 10) (nat_lit 0) (ec99905_2041_1_1128 e)

private theorem ec99905_2041_1_1338 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e) ec99905_2041_1_35 (ec99905_2041_1_1093 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e) ec99905_2041_1_35 (ec99905_2041_1_1129 e) (ec99905_2041_1_1093 e) (ec99905_2041_1_1227 e)

private theorem ec99905_2041_1_1804 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e)) → @LT.lt Real Real.instLT (ec99905_2041_1_654 e) (ec99905_2041_1_1129 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e) h

private theorem ec99905_2041_1_1806 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_1077 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e) (Nat.add ec99905_2041_1_275 ec99905_2041_1_502) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_1077 e) (nat_lit 0) (ec99905_2041_1_99 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_2041_1_1228 e)) (ec99905_2041_1_1225 e (nat_lit 1) (ec99905_2041_1_1077 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec99905_2041_1_1338 e)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_2041_1_1228 e) ec99905_2041_1_275 ec99905_2041_1_502 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_2041_1_1228 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_1129 e) (nat_lit 0) ec99905_2041_1_195 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_2041_1_1228 e)) (ec99905_2041_1_1226 e ec99905_2041_1_35 (ec99905_2041_1_1129 e) (ec99905_2041_1_1093 e) (ec99905_2041_1_1227 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_654 e) (ec99905_2041_1_1129 e) ((ec99905_2041_1_621 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_2041_1_93 e) ec99905_2041_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 5))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_13 e) (ec99905_2041_1_460 e ec_h0))) (ec99905_2041_1_1804 e h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_2041_1_1228 e) (ec99905_2041_1_1129 e) (ec99905_2041_1_1082 e) ec99905_2041_1_229 ec99905_2041_1_202 (ec99905_2041_1_1225 e ec99905_2041_1_35 (ec99905_2041_1_1129 e) (ec99905_2041_1_1093 e) (ec99905_2041_1_1227 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2041_1_1228 e) (ec99905_2041_1_1077 e) ec99905_2041_1_100 (nat_lit 10) (ec99905_2041_1_1226 e (nat_lit 1) (ec99905_2041_1_1077 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec99905_2041_1_1338 e))) (ec99905_2041_1_1272 e)))

private theorem ec99905_2041_1_1807 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_1129 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_1077 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_2041_1_1129 e) (ec99905_2041_1_1077 e) Bool.false (nat_lit 10) (nat_lit 1) (ec99905_2041_1_1128 e) ((by decide +kernel))).1 (ec99905_2041_1_1806 e ec_h0 h)

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

private theorem ec99905_9724_1_5 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_9724_1_8 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9724_1_5 e ec_h0).2

private theorem ec99905_9724_1_11 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9724_1_8 e ec_h0).1

private theorem ec99905_9724_1_33 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9724_1_28 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9724_1_28 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_9724_1_28 e)

private theorem ec99905_9724_1_34 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9724_1_28 e) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9724_1_28 e) y) b → @Eq Real x y → @Eq Real a b :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_9724_1_28 e)

private theorem ec99905_9724_1_39 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec99905_9724_1_28 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9724_1_28 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_9724_1_28 e)

private theorem ec99905_9724_1_47 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9724_1_24 e) ec99905_9724_1_17) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_9724_1_24 e) ec99905_9724_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 500))).1

private theorem ec99905_9724_1_50 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9724_1_4 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9724_1_20 (ec99905_9724_1_4 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec99905_9724_1_8 e ec_h0).2.1

private theorem ec99905_9724_1_57 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_9724_1_56)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_9724_1_56)) ec99905_9724_1_56) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec99905_9724_1_56

private theorem ec99905_9724_1_62 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9724_1_59 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9724_1_59 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_9724_1_59 e)

private theorem ec99905_9724_1_64 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9724_1_63 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec99905_9724_1_63 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_9724_1_63 e)

private theorem ec99905_9724_1_71 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9724_1_67 e) (ec99905_9724_1_67 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_9724_1_67 e)

private theorem ec99905_9724_1_72 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_9724_1_69 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_9724_1_69 e))) (ec99905_9724_1_69 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_9724_1_69 e)

private theorem ec99905_9724_1_73 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_9724_1_69 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9724_1_72 e).1

private theorem ec99905_9724_1_74 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_9724_1_69 e))) (ec99905_9724_1_69 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9724_1_72 e).2

private theorem ec99905_9724_1_77 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9724_1_22 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9724_1_22 e) (ec99905_9724_1_51 e))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9724_1_22 e) (ec99905_9724_1_51 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_9724_1_51 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9724_1_22 e)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec99905_9724_1_51 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9724_1_22 e) (ec99905_9724_1_51 e)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9724_1_22 e) → @LE.le Real Real.instLE (ec99905_9724_1_22 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_9724_1_51 e)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9724_1_22 e) (ec99905_9724_1_51 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec99905_9724_1_22 e) (ec99905_9724_1_51 e)).2

private theorem ec99905_9724_1_83 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec99905_9724_1_53 (ec99905_9724_1_24 e)) (ec99905_9724_1_24 e) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_9724_1_53 (ec99905_9724_1_24 e) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec99905_9724_1_125 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_9724_1_15 (ec99905_9724_1_114 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_9724_1_15 (ec99905_9724_1_114 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_15 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec99905_9724_1_15 (ec99905_9724_1_114 e)

private theorem ec99905_9724_1_126 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_9724_1_15 (ec99905_9724_1_114 e) ec99905_9724_1_15 (ec99905_9724_1_114 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec99905_9724_1_15 (ec99905_9724_1_114 e)

private theorem ec99905_9724_1_128 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_9724_1_15 (ec99905_9724_1_114 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_9724_1_15 (ec99905_9724_1_114 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_15 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec99905_9724_1_15 (ec99905_9724_1_114 e)

private theorem ec99905_9724_1_134 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9724_1_70 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9724_1_22 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_9724_1_70 e) (ec99905_9724_1_22 e) (ec99905_9724_1_11 e ec_h0) (ec99905_9724_1_73 e)

private theorem ec99905_9724_1_192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_9724_1_15 (ec99905_9724_1_114 e) ec99905_9724_1_6 (ec99905_9724_1_42 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec99905_9724_1_15 (ec99905_9724_1_114 e) ec99905_9724_1_6 (ec99905_9724_1_84 e) (ec99905_9724_1_42 e) (ec99905_9724_1_126 e)

private theorem ec99905_9724_1_225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)

private theorem ec99905_9724_1_226 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_91 (ec99905_9724_1_223 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)

private theorem ec99905_9724_1_227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)

private theorem ec99905_9724_1_228 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)

private theorem ec99905_9724_1_229 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_9724_1_224 e)

private theorem ec99905_9724_1_230 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_9724_1_224 e)

private theorem ec99905_9724_1_231 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_9724_1_224 e)

private theorem ec99905_9724_1_232 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_9724_1_224 e)

private theorem ec99905_9724_1_233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_9724_1_224 e)

private theorem ec99905_9724_1_234 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_9724_1_224 e)

private theorem ec99905_9724_1_235 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_9724_1_224 e)

private theorem ec99905_9724_1_236 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_9724_1_224 e)

private theorem ec99905_9724_1_237 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_9724_1_224 e)

private theorem ec99905_9724_1_238 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_9724_1_224 e)

private theorem ec99905_9724_1_239 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) ec99905_9724_1_20 ec99905_9724_1_95 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_9724_1_20) (Nat.mul n ec99905_9724_1_95) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_230 e ec99905_9724_1_20 ec99905_9724_1_95

private theorem ec99905_9724_1_242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_89 (ec99905_9724_1_220 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_89 (ec99905_9724_1_16 e) (ec99905_9724_1_220 e) (ec99905_9724_1_226 e)

private theorem ec99905_9724_1_243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_86 (ec99905_9724_1_218 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_86 (ec99905_9724_1_67 e) (ec99905_9724_1_218 e) (ec99905_9724_1_242 e)

private theorem ec99905_9724_1_244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_82 (ec99905_9724_1_217 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_82 (ec99905_9724_1_66 e) (ec99905_9724_1_217 e) (ec99905_9724_1_243 e)

private theorem ec99905_9724_1_245 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_81 (ec99905_9724_1_216 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_81 (ec99905_9724_1_28 e) (ec99905_9724_1_216 e) (ec99905_9724_1_244 e)

private theorem ec99905_9724_1_246 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (ec99905_9724_1_29 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 ec99905_9724_1_80) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e ec99905_9724_1_80 (ec99905_9724_1_29 e) (ec99905_9724_1_215 e) (ec99905_9724_1_245 e)

private theorem ec99905_9724_1_247 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_80 (ec99905_9724_1_215 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_80 (ec99905_9724_1_29 e) (ec99905_9724_1_215 e) (ec99905_9724_1_245 e)

private theorem ec99905_9724_1_248 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_75 (ec99905_9724_1_213 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_75 (ec99905_9724_1_76 e) (ec99905_9724_1_213 e) (ec99905_9724_1_247 e)

private theorem ec99905_9724_1_249 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_68 (ec99905_9724_1_210 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_68 (ec99905_9724_1_90 e) (ec99905_9724_1_210 e) (ec99905_9724_1_248 e)

private theorem ec99905_9724_1_250 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_69 e) ec99905_9724_1_31) ec99905_9724_1_163 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9724_1_76 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_69 e) ec99905_9724_1_31) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_139 ec99905_9724_1_163) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_237 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9724_1_76 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_69 e) ec99905_9724_1_31) ec99905_9724_1_139 ec99905_9724_1_163 (ec99905_9724_1_236 e (ec99905_9724_1_76 e) ec99905_9724_1_137 (nat_lit 65536) (ec99905_9724_1_228 e ec99905_9724_1_75 (ec99905_9724_1_76 e) (ec99905_9724_1_213 e) (ec99905_9724_1_247 e)))

private theorem ec99905_9724_1_251 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (ec99905_9724_1_90 e) ec99905_9724_1_136 → @Eq Real (ec99905_9724_1_90 e) (ec99905_9724_1_111 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_186 ec99905_9724_1_136) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_231 e (ec99905_9724_1_111 e) (ec99905_9724_1_90 e) ec99905_9724_1_186 ec99905_9724_1_136 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_9724_1_224 e) (ec99905_9724_1_66 e) (ec99905_9724_1_67 e) ec99905_9724_1_145 ec99905_9724_1_150 (ec99905_9724_1_228 e ec99905_9724_1_82 (ec99905_9724_1_66 e) (ec99905_9724_1_217 e) (ec99905_9724_1_243 e)) (ec99905_9724_1_228 e ec99905_9724_1_86 (ec99905_9724_1_67 e) (ec99905_9724_1_218 e) (ec99905_9724_1_242 e)))

private theorem ec99905_9724_1_252 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (ec99905_9724_1_92 e) ec99905_9724_1_133 → @Eq Real (ec99905_9724_1_92 e) (ec99905_9724_1_90 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_135 ec99905_9724_1_133) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_231 e (ec99905_9724_1_90 e) (ec99905_9724_1_92 e) ec99905_9724_1_135 ec99905_9724_1_133 (ec99905_9724_1_228 e ec99905_9724_1_68 (ec99905_9724_1_90 e) (ec99905_9724_1_210 e) (ec99905_9724_1_248 e))

private theorem ec99905_9724_1_253 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_61 (ec99905_9724_1_205 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_61 (ec99905_9724_1_92 e) (ec99905_9724_1_205 e) (ec99905_9724_1_249 e)

private theorem ec99905_9724_1_254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9724_1_92 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 ec99905_9724_1_61) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_228 e ec99905_9724_1_61 (ec99905_9724_1_92 e) (ec99905_9724_1_205 e) (ec99905_9724_1_249 e)

private theorem ec99905_9724_1_255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (ec99905_9724_1_92 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 ec99905_9724_1_61) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e ec99905_9724_1_61 (ec99905_9724_1_92 e) (ec99905_9724_1_205 e) (ec99905_9724_1_249 e)

private theorem ec99905_9724_1_256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9724_1_67 e) (ec99905_9724_1_40 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_146 ec99905_9724_1_148) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_231 e (ec99905_9724_1_40 e) (ec99905_9724_1_67 e) ec99905_9724_1_146 ec99905_9724_1_148 (ec99905_9724_1_236 e (ec99905_9724_1_28 e) ec99905_9724_1_143 (nat_lit 10) (ec99905_9724_1_228 e ec99905_9724_1_81 (ec99905_9724_1_28 e) (ec99905_9724_1_216 e) (ec99905_9724_1_244 e))) (ec99905_9724_1_227 e ec99905_9724_1_86 (ec99905_9724_1_67 e) (ec99905_9724_1_218 e) (ec99905_9724_1_242 e))

private theorem ec99905_9724_1_257 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (ec99905_9724_1_16 e) ec99905_9724_1_152 → @LE.le Real Real.instLE (ec99905_9724_1_92 e) (ec99905_9724_1_16 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_132 ec99905_9724_1_152) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_235 e (ec99905_9724_1_92 e) (ec99905_9724_1_16 e) ec99905_9724_1_132 ec99905_9724_1_152 (ec99905_9724_1_254 e)

private theorem ec99905_9724_1_258 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_146 ec99905_9724_1_148) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_256 e (ec99905_9724_1_34 e ec99905_9724_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99905_9724_1_20) (ec99905_9724_1_67 e) (ec99905_9724_1_40 e) (ec99905_9724_1_71 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec99905_9724_1_28 e) (nat_lit 10) ec99905_9724_1_20 (ec99905_9724_1_28 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_9724_1_63 e) (ec99905_9724_1_28 e) (ec99905_9724_1_63 e) (ec99905_9724_1_39 e ec99905_9724_1_20 (ec99905_9724_1_63 e) ec99905_9724_1_20 (ec99905_9724_1_63 e) (ec99905_9724_1_33 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec99905_9724_1_20) (ec99905_9724_1_64 e)) (ec99905_9724_1_33 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_9724_1_30 ec99905_9724_1_20 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_9724_1_13)))

private theorem ec99905_9724_1_259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_55 (ec99905_9724_1_203 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_55 (ec99905_9724_1_69 e) (ec99905_9724_1_203 e) (ec99905_9724_1_253 e)

private theorem ec99905_9724_1_260 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (ec99905_9724_1_69 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 ec99905_9724_1_55) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e ec99905_9724_1_55 (ec99905_9724_1_69 e) (ec99905_9724_1_203 e) (ec99905_9724_1_253 e)

private theorem ec99905_9724_1_261 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9724_1_69 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 ec99905_9724_1_55) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_228 e ec99905_9724_1_55 (ec99905_9724_1_69 e) (ec99905_9724_1_203 e) (ec99905_9724_1_253 e)

private theorem ec99905_9724_1_262 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9724_1_185) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_185 Bool.false (nat_lit 25599) (ec99905_9724_1_258 e)

private theorem ec99905_9724_1_263 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) ec99905_9724_1_31 ec99905_9724_1_101 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_69 e) ec99905_9724_1_31) (Nat.add ec99905_9724_1_130 ec99905_9724_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_234 e (ec99905_9724_1_69 e) ec99905_9724_1_31 ec99905_9724_1_130 ec99905_9724_1_101 (ec99905_9724_1_260 e)

private theorem ec99905_9724_1_264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (ec99905_9724_1_78 e) ec99905_9724_1_124 → @Eq Real (ec99905_9724_1_78 e) (ec99905_9724_1_69 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_131 ec99905_9724_1_124) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_231 e (ec99905_9724_1_69 e) (ec99905_9724_1_78 e) ec99905_9724_1_131 ec99905_9724_1_124 (ec99905_9724_1_261 e)

private theorem ec99905_9724_1_265 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9724_1_78 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 ec99905_9724_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_228 e ec99905_9724_1_52 (ec99905_9724_1_78 e) (ec99905_9724_1_197 e) (ec99905_9724_1_259 e)

private theorem ec99905_9724_1_266 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (ec99905_9724_1_78 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 ec99905_9724_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e ec99905_9724_1_52 (ec99905_9724_1_78 e) (ec99905_9724_1_197 e) (ec99905_9724_1_259 e)

private theorem ec99905_9724_1_267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_52 (ec99905_9724_1_197 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_52 (ec99905_9724_1_78 e) (ec99905_9724_1_197 e) (ec99905_9724_1_259 e)

private theorem ec99905_9724_1_268 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_190 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_187 ec99905_9724_1_190) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_187 ec99905_9724_1_190 Bool.false Bool.false (ec99905_9724_1_262 e)

private theorem ec99905_9724_1_269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (ec99905_9724_1_28 e) ec99905_9724_1_144 → @LE.le Real Real.instLE (ec99905_9724_1_78 e) (ec99905_9724_1_28 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_127 ec99905_9724_1_144) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_235 e (ec99905_9724_1_78 e) (ec99905_9724_1_28 e) ec99905_9724_1_127 ec99905_9724_1_144 (ec99905_9724_1_265 e)

private theorem ec99905_9724_1_270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) ec99905_9724_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 ec99905_9724_1_48) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e ec99905_9724_1_48 ec99905_9724_1_56 (ec99905_9724_1_194 e) (ec99905_9724_1_267 e)

private theorem ec99905_9724_1_271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9724_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 ec99905_9724_1_48) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_228 e ec99905_9724_1_48 ec99905_9724_1_56 (ec99905_9724_1_194 e) (ec99905_9724_1_267 e)

private theorem ec99905_9724_1_272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_48 (ec99905_9724_1_194 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_48 ec99905_9724_1_56 (ec99905_9724_1_194 e) (ec99905_9724_1_267 e)

private theorem ec99905_9724_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_9724_1_92 e) (ec99905_9724_1_16 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_132 ec99905_9724_1_152) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_257 e (ec99905_9724_1_227 e ec99905_9724_1_89 (ec99905_9724_1_16 e) (ec99905_9724_1_220 e) (ec99905_9724_1_226 e))

private theorem ec99905_9724_1_274 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_132 ec99905_9724_1_152) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_273 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_9724_1_88 e) (ec99905_9724_1_4 e) (@OAI.NumberTheory.Transcendence.Mobile.Config.Valid.ell_ge (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.valid e)) ((ec99905_9724_1_77 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9724_1_70 e) (ec99905_9724_1_22 e) (ec99905_9724_1_73 e) (ec99905_9724_1_11 e ec_h0))))

private theorem ec99905_9724_1_275 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) ec99905_9724_1_65 ec99905_9724_1_120 → @Eq Real ec99905_9724_1_65 ec99905_9724_1_56 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_122 ec99905_9724_1_120) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_231 e ec99905_9724_1_56 ec99905_9724_1_65 ec99905_9724_1_122 ec99905_9724_1_120 (ec99905_9724_1_271 e)

private theorem ec99905_9724_1_276 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9724_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 ec99905_9724_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_228 e ec99905_9724_1_46 ec99905_9724_1_65 (ec99905_9724_1_178 e) (ec99905_9724_1_272 e)

private theorem ec99905_9724_1_277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) ec99905_9724_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 ec99905_9724_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e ec99905_9724_1_46 ec99905_9724_1_65 (ec99905_9724_1_178 e) (ec99905_9724_1_272 e)

private theorem ec99905_9724_1_278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_46 (ec99905_9724_1_178 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_46 ec99905_9724_1_65 (ec99905_9724_1_178 e) (ec99905_9724_1_272 e)

private theorem ec99905_9724_1_279 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9724_1_182) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_238 e ec99905_9724_1_182 Bool.false (nat_lit 25599) (ec99905_9724_1_274 e ec_h0)

private theorem ec99905_9724_1_280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9724_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 ec99905_9724_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_228 e ec99905_9724_1_41 ec99905_9724_1_12 (ec99905_9724_1_167 e) (ec99905_9724_1_278 e)

private theorem ec99905_9724_1_281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) ec99905_9724_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 ec99905_9724_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e ec99905_9724_1_41 ec99905_9724_1_12 (ec99905_9724_1_167 e) (ec99905_9724_1_278 e)

private theorem ec99905_9724_1_282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_41 (ec99905_9724_1_167 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_41 ec99905_9724_1_12 (ec99905_9724_1_167 e) (ec99905_9724_1_278 e)

private theorem ec99905_9724_1_283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (ec99905_9724_1_29 e) ec99905_9724_1_140 → @LE.le Real Real.instLE ec99905_9724_1_65 (ec99905_9724_1_29 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_119 ec99905_9724_1_140) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_235 e ec99905_9724_1_65 (ec99905_9724_1_29 e) ec99905_9724_1_119 ec99905_9724_1_140 (ec99905_9724_1_276 e)

private theorem ec99905_9724_1_284 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_9724_1_12)) (Nat.mul (nat_lit 256) ec99905_9724_1_116) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_236 e ec99905_9724_1_12 ec99905_9724_1_116 (nat_lit 256) (ec99905_9724_1_280 e)

private theorem ec99905_9724_1_285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9724_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 ec99905_9724_1_38) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_228 e ec99905_9724_1_38 ec99905_9724_1_10 (ec99905_9724_1_157 e) (ec99905_9724_1_282 e)

private theorem ec99905_9724_1_286 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_38 (ec99905_9724_1_157 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_38 ec99905_9724_1_10 (ec99905_9724_1_157 e) (ec99905_9724_1_282 e)

private theorem ec99905_9724_1_287 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) ec99905_9724_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 ec99905_9724_1_38) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e ec99905_9724_1_38 ec99905_9724_1_10 (ec99905_9724_1_157 e) (ec99905_9724_1_282 e)

private theorem ec99905_9724_1_288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_9724_1_10) (Nat.mul (nat_lit 1) ec99905_9724_1_110) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_230 e ec99905_9724_1_10 ec99905_9724_1_110 (nat_lit 1) (ec99905_9724_1_287 e)

private theorem ec99905_9724_1_289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9724_1_60) ec99905_9724_1_107 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_9724_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9724_1_60) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_121 ec99905_9724_1_107) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_235 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_9724_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9724_1_60) ec99905_9724_1_121 ec99905_9724_1_107 (ec99905_9724_1_284 e)

private theorem ec99905_9724_1_290 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_26 (ec99905_9724_1_154 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_26 ec99905_9724_1_9 (ec99905_9724_1_154 e) (ec99905_9724_1_286 e)

private theorem ec99905_9724_1_291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9724_1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 ec99905_9724_1_26) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_228 e ec99905_9724_1_26 ec99905_9724_1_9 (ec99905_9724_1_154 e) (ec99905_9724_1_286 e)

private theorem ec99905_9724_1_292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) ec99905_9724_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 ec99905_9724_1_26) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e ec99905_9724_1_26 ec99905_9724_1_9 (ec99905_9724_1_154 e) (ec99905_9724_1_286 e)

private theorem ec99905_9724_1_293 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) ec99905_9724_1_60 ec99905_9724_1_103 → @Eq Real ec99905_9724_1_10 ec99905_9724_1_60 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_112 ec99905_9724_1_103) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_233 e ec99905_9724_1_10 ec99905_9724_1_60 ec99905_9724_1_112 ec99905_9724_1_103 (ec99905_9724_1_285 e)

private theorem ec99905_9724_1_294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9724_1_76 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9724_1_29 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_142 ec99905_9724_1_138) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_231 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9724_1_29 e)) (ec99905_9724_1_76 e) ec99905_9724_1_142 ec99905_9724_1_138 (ec99905_9724_1_236 e (ec99905_9724_1_29 e) ec99905_9724_1_141 (nat_lit 1000) (ec99905_9724_1_228 e ec99905_9724_1_80 (ec99905_9724_1_29 e) (ec99905_9724_1_215 e) (ec99905_9724_1_245 e))) (ec99905_9724_1_227 e ec99905_9724_1_75 (ec99905_9724_1_76 e) (ec99905_9724_1_213 e) (ec99905_9724_1_247 e))

private theorem ec99905_9724_1_295 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_142 ec99905_9724_1_138) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_294 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_9724_1_24 e) ec99905_9724_1_17 ((by decide +kernel))).2.2.1

private theorem ec99905_9724_1_296 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) ec99905_9724_1_12 ec99905_9724_1_117 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9724_1_19 ec99905_9724_1_12) (Nat.add ec99905_9724_1_115 ec99905_9724_1_117) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_234 e ec99905_9724_1_19 ec99905_9724_1_12 ec99905_9724_1_115 ec99905_9724_1_117 (ec99905_9724_1_288 e)

private theorem ec99905_9724_1_297 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9724_1_60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 ec99905_9724_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_228 e ec99905_9724_1_18 ec99905_9724_1_60 (ec99905_9724_1_118 e) (ec99905_9724_1_290 e)

private theorem ec99905_9724_1_298 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) ec99905_9724_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 ec99905_9724_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e ec99905_9724_1_18 ec99905_9724_1_60 (ec99905_9724_1_118 e) (ec99905_9724_1_290 e)

private theorem ec99905_9724_1_299 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_18 (ec99905_9724_1_118 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_18 ec99905_9724_1_60 (ec99905_9724_1_118 e) (ec99905_9724_1_290 e)

private theorem ec99905_9724_1_300 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9724_1_19 ec99905_9724_1_12) ec99905_9724_1_164 → @Eq Real ec99905_9724_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9724_1_19 ec99905_9724_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_109 ec99905_9724_1_164) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_233 e ec99905_9724_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9724_1_19 ec99905_9724_1_12) ec99905_9724_1_109 ec99905_9724_1_164 (ec99905_9724_1_291 e)

private theorem ec99905_9724_1_301 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 16777215999)) ec99905_9724_1_181) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_181 Bool.false (nat_lit 16777215999) (ec99905_9724_1_295 e)

private theorem ec99905_9724_1_302 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_0 ec99905_9724_1_43 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_0 (ec99905_9724_1_87 e) ec99905_9724_1_43 (ec99905_9724_1_299 e)

private theorem ec99905_9724_1_303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (ec99905_9724_1_87 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 ec99905_9724_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e ec99905_9724_1_0 (ec99905_9724_1_87 e) ec99905_9724_1_43 (ec99905_9724_1_299 e)

private theorem ec99905_9724_1_304 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9724_1_87 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 ec99905_9724_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_228 e ec99905_9724_1_0 (ec99905_9724_1_87 e) ec99905_9724_1_43 (ec99905_9724_1_299 e)

private theorem ec99905_9724_1_305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9724_1_60)) (Nat.mul (nat_lit 100) ec99905_9724_1_104) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_236 e ec99905_9724_1_60 ec99905_9724_1_104 (nat_lit 100) (ec99905_9724_1_297 e)

private theorem ec99905_9724_1_306 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9724_1_60) (Nat.mul (nat_lit 595) ec99905_9724_1_103) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_230 e ec99905_9724_1_60 ec99905_9724_1_103 (nat_lit 595) (ec99905_9724_1_298 e)

private theorem ec99905_9724_1_307 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) ec99905_9724_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e (nat_lit 1) ec99905_9724_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6912280094753200)) (ec99905_9724_1_302 e)

private theorem ec99905_9724_1_308 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9724_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_228 e (nat_lit 1) ec99905_9724_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6912280094753200)) (ec99905_9724_1_302 e)

private theorem ec99905_9724_1_309 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9724_1_20) ec99905_9724_1_99 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9724_1_60) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9724_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_108 ec99905_9724_1_99) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_237 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9724_1_60) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9724_1_20) ec99905_9724_1_108 ec99905_9724_1_99 (ec99905_9724_1_305 e)

private theorem ec99905_9724_1_310 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_200 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_183 ec99905_9724_1_200) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_183 ec99905_9724_1_200 Bool.false Bool.false (ec99905_9724_1_301 e)

private theorem ec99905_9724_1_311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_29 e) ec99905_9724_1_9) ec99905_9724_1_169 → @Eq Real (ec99905_9724_1_87 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_29 e) ec99905_9724_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_98 ec99905_9724_1_169) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_233 e (ec99905_9724_1_87 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_29 e) ec99905_9724_1_9) ec99905_9724_1_98 ec99905_9724_1_169 (ec99905_9724_1_304 e)

private theorem ec99905_9724_1_312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_9724_1_78 e) (ec99905_9724_1_28 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_127 ec99905_9724_1_144) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_269 e (ec99905_9724_1_227 e ec99905_9724_1_81 (ec99905_9724_1_28 e) (ec99905_9724_1_216 e) (ec99905_9724_1_244 e))

private theorem ec99905_9724_1_313 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_127 ec99905_9724_1_144) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_312 e (ec99905_9724_1_134 e ec_h0)

private theorem ec99905_9724_1_314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9724_1_90 e) (ec99905_9724_1_111 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_186 ec99905_9724_1_136) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_251 e (ec99905_9724_1_227 e ec99905_9724_1_68 (ec99905_9724_1_90 e) (ec99905_9724_1_210 e) (ec99905_9724_1_248 e))

private theorem ec99905_9724_1_315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9724_1_20)) (Nat.mul (nat_lit 100) ec99905_9724_1_96) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_236 e ec99905_9724_1_20 ec99905_9724_1_96 (nat_lit 100) (ec99905_9724_1_308 e)

private theorem ec99905_9724_1_316 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9724_1_20) (Nat.mul (nat_lit 70) ec99905_9724_1_95) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_239 e (nat_lit 70) (ec99905_9724_1_307 e)

private theorem ec99905_9724_1_317 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_9724_1_20) (Nat.mul (nat_lit 1048576) ec99905_9724_1_95) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_239 e (nat_lit 1048576) (ec99905_9724_1_307 e)

private theorem ec99905_9724_1_318 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 255999)) ec99905_9724_1_177) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_238 e ec99905_9724_1_177 Bool.false (nat_lit 255999) (ec99905_9724_1_313 e ec_h0)

private theorem ec99905_9724_1_319 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_186 ec99905_9724_1_136) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_314 e (ec99905_9724_1_34 e (ec99905_9724_1_59 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_32 e) ec99905_9724_1_30) (ec99905_9724_1_90 e) (ec99905_9724_1_111 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_9724_1_49 e (ec99905_9724_1_59 e)) (ec99905_9724_1_90 e) (ec99905_9724_1_113 e) (ec99905_9724_1_39 e (ec99905_9724_1_59 e) (ec99905_9724_1_63 e) (ec99905_9724_1_85 e) (ec99905_9724_1_113 e) (ec99905_9724_1_33 e) (ec99905_9724_1_62 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_9724_1_59 e) (ec99905_9724_1_63 e) ec99905_9724_1_20 (ec99905_9724_1_63 e) (ec99905_9724_1_64 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_9724_1_59 e) (ec99905_9724_1_28 e) (ec99905_9724_1_85 e) (ec99905_9724_1_63 e) (ec99905_9724_1_113 e) (ec99905_9724_1_62 e) (ec99905_9724_1_33 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_9724_1_59 e) ec99905_9724_1_20 (ec99905_9724_1_63 e) (ec99905_9724_1_63 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_9724_1_63 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec99905_9724_1_28 e) (ec99905_9724_1_32 e) ec99905_9724_1_30 (ec99905_9724_1_66 e) (ec99905_9724_1_67 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_9724_1_66 e)) (ec99905_9724_1_71 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec99905_9724_1_14 e) ec99905_9724_1_13))

private theorem ec99905_9724_1_320 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9724_1_20 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add (nat_lit 0) ec99905_9724_1_95) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_237 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9724_1_20 (nat_lit 0) ec99905_9724_1_95 (ec99905_9724_1_232 e) (ec99905_9724_1_307 e)

private theorem ec99905_9724_1_321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add (nat_lit 0) ec99905_9724_1_95) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_320 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_9724_1_322 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) ec99905_9724_1_56 ec99905_9724_1_123 → @Eq Real ec99905_9724_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9724_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_97 ec99905_9724_1_123) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_231 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9724_1_20) ec99905_9724_1_56 ec99905_9724_1_97 ec99905_9724_1_123 (ec99905_9724_1_315 e)

private theorem ec99905_9724_1_323 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9724_1_92 e) (ec99905_9724_1_90 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_135 ec99905_9724_1_133) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_252 e (ec99905_9724_1_255 e)

private theorem ec99905_9724_1_324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_135 ec99905_9724_1_133) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_323 e (ec99905_9724_1_77 e).2.1

private theorem ec99905_9724_1_325 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 1677453161924429)) ec99905_9724_1_100) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_100 Bool.true (nat_lit 1677453161924429) (ec99905_9724_1_321 e)

private theorem ec99905_9724_1_326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_9724_1_16 e) (ec99905_9724_1_87 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_151 ec99905_9724_1_102) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_237 e (ec99905_9724_1_16 e) (ec99905_9724_1_87 e) ec99905_9724_1_151 ec99905_9724_1_102 (ec99905_9724_1_228 e ec99905_9724_1_89 (ec99905_9724_1_16 e) (ec99905_9724_1_220 e) (ec99905_9724_1_226 e)) (ec99905_9724_1_303 e)

private theorem ec99905_9724_1_327 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9724_1_199) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_199 Bool.false (nat_lit 25599) (ec99905_9724_1_319 e)

private theorem ec99905_9724_1_328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9724_1_176) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_176 Bool.false (nat_lit 25599) (ec99905_9724_1_324 e)

private theorem ec99905_9724_1_329 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_9724_1_65 (ec99905_9724_1_29 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_119 ec99905_9724_1_140) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_283 e (ec99905_9724_1_246 e)

private theorem ec99905_9724_1_330 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_119 ec99905_9724_1_140) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_329 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_9724_1_58 (ec99905_9724_1_24 e) (ec99905_9724_1_5 e ec_h0).1 ec99905_9724_1_57.1)

private theorem ec99905_9724_1_331 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_153 ec99905_9724_1_184) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_229 e ec99905_9724_1_153 ec99905_9724_1_184 Bool.false Bool.false (ec99905_9724_1_238 e ec99905_9724_1_149 Bool.false (nat_lit 25599) (ec99905_9724_1_235 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9724_1_66 e) (nat_lit 0) ec99905_9724_1_147 (ec99905_9724_1_232 e) (ec99905_9724_1_227 e ec99905_9724_1_82 (ec99905_9724_1_66 e) (ec99905_9724_1_217 e) (ec99905_9724_1_243 e)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_9724_1_28 e) (ec99905_9724_1_32 e)).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9724_1_78 e) (ec99905_9724_1_28 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9724_1_69 e) (ec99905_9724_1_78 e) (ec99905_9724_1_47 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec99905_9724_1_78 e) (ec99905_9724_1_69 e) (ec99905_9724_1_74 e))) (ec99905_9724_1_134 e ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_9724_1_14 e)).1))) (ec99905_9724_1_279 e ec_h0)

private theorem ec99905_9724_1_332 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 16777215974399)) ec99905_9724_1_173) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_238 e ec99905_9724_1_173 Bool.false (nat_lit 16777215974399) (ec99905_9724_1_330 e ec_h0)

private theorem ec99905_9724_1_333 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_180 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_175 ec99905_9724_1_180) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_229 e ec99905_9724_1_175 ec99905_9724_1_180 Bool.false Bool.false (ec99905_9724_1_332 e ec_h0)

private theorem ec99905_9724_1_334 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_29 e) ec99905_9724_1_9) (Nat.add ec99905_9724_1_140 ec99905_9724_1_106) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_234 e (ec99905_9724_1_29 e) ec99905_9724_1_9 ec99905_9724_1_140 ec99905_9724_1_106 (ec99905_9724_1_246 e) (ec99905_9724_1_292 e)

private theorem ec99905_9724_1_335 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9724_1_78 e) (ec99905_9724_1_69 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_131 ec99905_9724_1_124) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_264 e (ec99905_9724_1_266 e)

private theorem ec99905_9724_1_336 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_131 ec99905_9724_1_124) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_335 e (ec99905_9724_1_74 e)

private theorem ec99905_9724_1_337 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 255999)) ec99905_9724_1_170) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_170 Bool.false (nat_lit 255999) (ec99905_9724_1_336 e)

private theorem ec99905_9724_1_338 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_179 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_172 ec99905_9724_1_179) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_172 ec99905_9724_1_179 Bool.false Bool.false (ec99905_9724_1_337 e)

private theorem ec99905_9724_1_339 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9724_1_65 ec99905_9724_1_56 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_122 ec99905_9724_1_120) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_275 e (ec99905_9724_1_277 e)

private theorem ec99905_9724_1_340 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_122 ec99905_9724_1_120) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_339 e ec99905_9724_1_57.2

private theorem ec99905_9724_1_341 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 16777215974399)) ec99905_9724_1_166) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_166 Bool.false (nat_lit 16777215974399) (ec99905_9724_1_340 e)

private theorem ec99905_9724_1_342 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_69 e) ec99905_9724_1_31) (Nat.add ec99905_9724_1_130 ec99905_9724_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_263 e (ec99905_9724_1_317 e)

private theorem ec99905_9724_1_343 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9724_1_19 ec99905_9724_1_12) (Nat.add ec99905_9724_1_115 ec99905_9724_1_117) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_296 e (ec99905_9724_1_281 e)

private theorem ec99905_9724_1_344 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9724_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9724_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_97 ec99905_9724_1_123) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_322 e (ec99905_9724_1_270 e)

private theorem ec99905_9724_1_345 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_97 ec99905_9724_1_123) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_344 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_9724_1_56 ec99905_9724_1_20 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))

private theorem ec99905_9724_1_346 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9724_1_10 ec99905_9724_1_60 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_112 ec99905_9724_1_103) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_293 e (ec99905_9724_1_298 e)

private theorem ec99905_9724_1_347 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_112 ec99905_9724_1_103) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_346 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec99905_9724_1_348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 16777215974399)) ec99905_9724_1_160) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_160 Bool.false (nat_lit 16777215974399) (ec99905_9724_1_345 e)

private theorem ec99905_9724_1_349 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_9724_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9724_1_60) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_121 ec99905_9724_1_107) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_289 e (ec99905_9724_1_306 e)

private theorem ec99905_9724_1_350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_121 ec99905_9724_1_107) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_349 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_9724_1_351 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9724_1_158) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_158 Bool.false (nat_lit 25599) (ec99905_9724_1_347 e)

private theorem ec99905_9724_1_352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 99)) ec99905_9724_1_161) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_161 Bool.false (nat_lit 99) (ec99905_9724_1_350 e)

private theorem ec99905_9724_1_353 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_208 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_162 ec99905_9724_1_208) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_162 ec99905_9724_1_208 Bool.false Bool.false (ec99905_9724_1_348 e)

private theorem ec99905_9724_1_354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_204 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_159 ec99905_9724_1_204) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_159 ec99905_9724_1_204 Bool.false Bool.false (ec99905_9724_1_351 e)

private theorem ec99905_9724_1_355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_105 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_165 ec99905_9724_1_105) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_165 ec99905_9724_1_105 Bool.false Bool.true (ec99905_9724_1_352 e)

private theorem ec99905_9724_1_356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9724_1_60) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9724_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_108 ec99905_9724_1_99) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_309 e (ec99905_9724_1_316 e)

private theorem ec99905_9724_1_357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_108 ec99905_9724_1_99) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_356 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec99905_9724_1_358 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 850)) ec99905_9724_1_155) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_155 Bool.true (nat_lit 850) (ec99905_9724_1_357 e)

private theorem ec99905_9724_1_359 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_183 ec99905_9724_1_200) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_310 e (ec99905_9724_1_327 e)

private theorem ec99905_9724_1_360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_168 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_156 ec99905_9724_1_168) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_156 ec99905_9724_1_168 Bool.true Bool.false (ec99905_9724_1_358 e)

private theorem ec99905_9724_1_361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9724_1_76 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_69 e) ec99905_9724_1_31) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_139 ec99905_9724_1_163) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_250 e (ec99905_9724_1_342 e)

private theorem ec99905_9724_1_362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_139 ec99905_9724_1_163) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_361 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_9724_1_69 e)).2.1 (ec99905_9724_1_47 e))

private theorem ec99905_9724_1_363 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 255999)) ec99905_9724_1_195) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_195 Bool.true (nat_lit 255999) (ec99905_9724_1_362 e)

private theorem ec99905_9724_1_364 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9724_1_87 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_29 e) ec99905_9724_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_98 ec99905_9724_1_169) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_311 e (ec99905_9724_1_334 e)

private theorem ec99905_9724_1_365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_175 ec99905_9724_1_180) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_333 e ec_h0 (ec99905_9724_1_318 e ec_h0)

private theorem ec99905_9724_1_366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_172 ec99905_9724_1_179) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_338 e (ec99905_9724_1_328 e)

private theorem ec99905_9724_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_214 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_202 ec99905_9724_1_214) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_202 ec99905_9724_1_214 Bool.false Bool.false (ec99905_9724_1_366 e)

private theorem ec99905_9724_1_368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9724_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9724_1_19 ec99905_9724_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_109 ec99905_9724_1_164) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_300 e (ec99905_9724_1_343 e)

private theorem ec99905_9724_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_109 ec99905_9724_1_164) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_368 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec99905_9724_1_370 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9724_1_188) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_188 Bool.false (nat_lit 25599) (ec99905_9724_1_369 e)

private theorem ec99905_9724_1_371 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_165 ec99905_9724_1_105) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_355 e (ec99905_9724_1_325 e)

private theorem ec99905_9724_1_372 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_198 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_189 ec99905_9724_1_198) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_189 ec99905_9724_1_198 Bool.true Bool.true (ec99905_9724_1_371 e)

private theorem ec99905_9724_1_373 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_187 ec99905_9724_1_190) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_268 e (ec99905_9724_1_370 e)

private theorem ec99905_9724_1_374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_209 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_207 ec99905_9724_1_209) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_207 ec99905_9724_1_209 Bool.false Bool.false (ec99905_9724_1_373 e)

private theorem ec99905_9724_1_375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_156 ec99905_9724_1_168) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_360 e (ec99905_9724_1_341 e)

private theorem ec99905_9724_1_376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_162 ec99905_9724_1_208) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_353 e (ec99905_9724_1_359 e)

private theorem ec99905_9724_1_377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_159 ec99905_9724_1_204) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_354 e (ec99905_9724_1_365 e ec_h0)

private theorem ec99905_9724_1_378 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_202 ec99905_9724_1_214) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_367 e (ec99905_9724_1_376 e)

private theorem ec99905_9724_1_379 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_189 ec99905_9724_1_198) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_372 e (ec99905_9724_1_375 e)

private theorem ec99905_9724_1_380 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_222 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_211 ec99905_9724_1_222) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_211 ec99905_9724_1_222 Bool.true Bool.false (ec99905_9724_1_379 e)

private theorem ec99905_9724_1_381 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_207 ec99905_9724_1_209) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_374 e (ec99905_9724_1_377 e ec_h0)

private theorem ec99905_9724_1_382 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_221 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_219 ec99905_9724_1_221) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_229 e ec99905_9724_1_219 ec99905_9724_1_221 Bool.false Bool.true (ec99905_9724_1_381 e ec_h0)

private theorem ec99905_9724_1_383 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_211 ec99905_9724_1_222) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_380 e (ec99905_9724_1_378 e)

private theorem ec99905_9724_1_384 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_241 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_240 ec99905_9724_1_241) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_240 ec99905_9724_1_241 Bool.true Bool.true (ec99905_9724_1_383 e)

private theorem ec99905_9724_1_385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9724_1_4 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_50 e ec_h0

private theorem ec99905_9724_1_386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec99905_9724_1_84 e) (ec99905_9724_1_4 e)) → @LT.lt Real Real.instLT (ec99905_9724_1_4 e) (ec99905_9724_1_84 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec99905_9724_1_84 e) (ec99905_9724_1_4 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec99905_9724_1_84 e) (ec99905_9724_1_4 e) h

private theorem ec99905_9724_1_387 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_9724_1_84 e) (ec99905_9724_1_4 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_9724_1_84 e) (ec99905_9724_1_4 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) (Nat.add ec99905_9724_1_240 ec99905_9724_1_241) (ec99905_9724_1_384 e (ec99905_9724_1_382 e ec_h0 (ec99905_9724_1_229 e ec99905_9724_1_206 ec99905_9724_1_212 Bool.true Bool.false (ec99905_9724_1_229 e ec99905_9724_1_174 ec99905_9724_1_196 Bool.true Bool.true (ec99905_9724_1_238 e ec99905_9724_1_171 Bool.true (nat_lit 25599) (ec99905_9724_1_326 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec99905_9724_1_4 e) (ec99905_9724_1_84 e) (ec99905_9724_1_386 e h) (ec99905_9724_1_385 e ec_h0)))) (ec99905_9724_1_363 e)) (ec99905_9724_1_229 e ec99905_9724_1_193 ec99905_9724_1_201 Bool.false Bool.false (ec99905_9724_1_238 e ec99905_9724_1_191 Bool.false (nat_lit 25599) (ec99905_9724_1_364 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_9724_1_84 e) (ec99905_9724_1_24 e) Bool.false (nat_lit 10) (nat_lit 1) (ec99905_9724_1_83 e) ((by decide +kernel))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec99905_9724_1_15 (ec99905_9724_1_114 e) (Nat.add ec99905_9724_1_44 ec99905_9724_1_54) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9724_1_24 e) (nat_lit 0) (ec99905_9724_1_23 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_9724_1_129 e)) (ec99905_9724_1_128 e (nat_lit 1) (ec99905_9724_1_24 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec99905_9724_1_192 e)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_9724_1_129 e) ec99905_9724_1_44 ec99905_9724_1_54 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_9724_1_129 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9724_1_84 e) (nat_lit 0) ec99905_9724_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_9724_1_129 e)) (ec99905_9724_1_125 e ec99905_9724_1_6 (ec99905_9724_1_84 e) (ec99905_9724_1_42 e) (ec99905_9724_1_126 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9724_1_4 e) (ec99905_9724_1_84 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9724_1_4 e) (ec99905_9724_1_385 e ec_h0)) (ec99905_9724_1_386 e h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_9724_1_129 e) (ec99905_9724_1_84 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_9724_1_24 e)) ec99905_9724_1_37 ec99905_9724_1_36 (ec99905_9724_1_128 e ec99905_9724_1_6 (ec99905_9724_1_84 e) (ec99905_9724_1_42 e) (ec99905_9724_1_126 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_9724_1_129 e) (ec99905_9724_1_24 e) ec99905_9724_1_25 (nat_lit 10) (ec99905_9724_1_125 e (nat_lit 1) (ec99905_9724_1_24 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec99905_9724_1_192 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_9724_1_84 e) (ec99905_9724_1_24 e) Bool.false (nat_lit 10) (nat_lit 0) (ec99905_9724_1_83 e)))))))) (ec99905_9724_1_331 e ec_h0))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma s_le_ell_oai : 10*(e.s:ℝ) ≤ e.ℓ := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_9724_1_84 e) (ec99905_9724_1_4 e)) (ec99905_9724_1_387 e ec_h0)))

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.s_le_ell_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.s_le_ell_oai
