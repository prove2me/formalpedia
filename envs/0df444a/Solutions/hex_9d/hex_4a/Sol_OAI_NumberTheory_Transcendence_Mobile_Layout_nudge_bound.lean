-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.nudge_bound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:47:04.758426+00:00
-- url     : https://prove2.me/submissions/4572b2b7-b564-4492-98d6-30e1fe033cfb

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
import Definitions.hex_b1.hex_9e.Def_OAIQ840LP010
import Theorems.hex_37.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe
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
import Theorems.hex_1f.hex_e4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Project_posLe
import Theorems.hex_4c.hex_a2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe
import Theorems.hex_76.hex_22.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe
import Theorems.hex_05.hex_5e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe
import Theorems.hex_39.hex_b6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken
import Theorems.hex_dd.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_24.hex_3f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_negate
import Theorems.hex_ce.hex_47.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule
import Theorems.hex_c8.hex_89.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq
import Theorems.hex_1b.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe
import Theorems.hex_2e.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLt
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_10.hex_80.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule
import Theorems.hex_73.hex_f9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false
import Theorems.hex_79.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_max_rules
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_29.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules
import Theorems.hex_f9.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_28.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS
import Theorems.hex_7d.hex_26.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_e4.hex_c8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe
import Theorems.hex_25.hex_0f.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale
import Theorems.hex_66.hex_2d.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_s_le_ell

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
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Steps
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three local collapse steps

We start with a machine for a unit specialization of the source. The
de Rham vectors are also assumed reasonably small. There is a trail
(with controlled rank and precision costs) to a down gate:

* Bridge: exact gauge change, then perturb.
* Terminal: remark exactly, localize, invoke the terminal criterion.
* Archimedean: remark exactly, localize, nudge via clock gauge, undo
  the localization, and perturb samples.

No boundedness of any intermediate machine is needed.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith

variable {e : Layout} {w w' : e.WorldData} {z z' : e.SampleData}
  {G : Strategy e.setup} {t r : ℝ} {K : Type} [NormedField K] [CharZero K]

variable [Big e]

variable {σ : GQ} {g : GL e.B e.Z}

private theorem ec48820_5413_1_14 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale e ec_h0

private theorem ec48820_5413_1_19 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec48820_5413_1_14 e ec_h0).2

private theorem ec48820_5413_1_20 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec48820_5413_1_14 e ec_h0).1

private theorem ec48820_5413_1_21 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec48820_5413_1_19 e ec_h0).1

private theorem ec48820_5413_1_22 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec48820_5413_1_23 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec48820_5413_1_19 e ec_h0).2

private theorem ec48820_5413_1_24 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec48820_5413_1_13 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_13 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec48820_5413_1_13 e)

private theorem ec48820_5413_1_25 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec48820_5413_1_13 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec48820_5413_1_13 e)

private theorem ec48820_5413_1_26 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec48820_5413_1_6 e))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec48820_5413_1_6 e)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec48820_5413_1_6 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec48820_5413_1_6 e)

private theorem ec48820_5413_1_42 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec48820_5413_1_22 (nat_lit 0) (nat_lit 64)

private theorem ec48820_5413_1_56 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec48820_5413_1_46 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec48820_5413_1_46 e)

private theorem ec48820_5413_1_75 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_45 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_45 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_45 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_45 e) → @LE.le Real Real.instLE (ec48820_5413_1_45 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec48820_5413_1_45 e)

private theorem ec48820_5413_1_88 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec48820_5413_1_67 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec48820_5413_1_67 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec48820_5413_1_67

private theorem ec48820_5413_1_110 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_46 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_46 e) → @LT.lt Real Real.instLT (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48820_5413_1_46 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48820_5413_1_46 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_46 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_46 e) → @LE.le Real Real.instLE (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48820_5413_1_46 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48820_5413_1_46 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_46 e) → @LE.le Real Real.instLE (ec48820_5413_1_46 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LE.le Real Real.instLE (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_46 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_46 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_13 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec48820_5413_1_46 e) (ec48820_5413_1_13 e)

private theorem ec48820_5413_1_121 :
    @LE.le Real Real.instLE ec48820_5413_1_66 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec48820_5413_1_66 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec48820_5413_1_167 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48820_5413_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_41 (ec48820_5413_1_13 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec48820_5413_1_23 e ec_h0)

private theorem ec48820_5413_1_170 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_46 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_46 e) ec48820_5413_1_30)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_46 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_46 e) ec48820_5413_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_46 e) ec48820_5413_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48820_5413_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_46 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_46 e) → @LE.le Real Real.instLE (ec48820_5413_1_46 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_46 e) ec48820_5413_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec48820_5413_1_46 e) ec48820_5413_1_30 ((by decide +kernel))

private theorem ec48820_5413_1_171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_46 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_46 e) ec48820_5413_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_46 e) ec48820_5413_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48820_5413_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_46 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_46 e) → @LE.le Real Real.instLE (ec48820_5413_1_46 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_46 e) ec48820_5413_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec48820_5413_1_170 e).2

private theorem ec48820_5413_1_172 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_45 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) ec48820_5413_1_32)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) ec48820_5413_1_32)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48820_5413_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_45 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_45 e) → @LE.le Real Real.instLE (ec48820_5413_1_45 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) ec48820_5413_1_32) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec48820_5413_1_75 e ec48820_5413_1_32 ((by decide +kernel))).2

private theorem ec48820_5413_1_173 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_45 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) ec48820_5413_1_39)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) ec48820_5413_1_39)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48820_5413_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_45 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_45 e) → @LE.le Real Real.instLE (ec48820_5413_1_45 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) ec48820_5413_1_39) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec48820_5413_1_75 e ec48820_5413_1_39 ((by decide +kernel))).2

private theorem ec48820_5413_1_180 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_166 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec48820_5413_1_166 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec48820_5413_1_166 e)

private theorem ec48820_5413_1_189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) ec48820_5413_1_39)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48820_5413_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_45 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec48820_5413_1_173 e).2.1

private theorem ec48820_5413_1_213 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec48820_5413_1_210)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec48820_5413_1_210)) ec48820_5413_1_210) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec48820_5413_1_210

private theorem ec48820_5413_1_216 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec48820_5413_1_210) :=
  ec48820_5413_1_213.1

private theorem ec48820_5413_1_217 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec48820_5413_1_210)) ec48820_5413_1_210 :=
  ec48820_5413_1_213.2

private theorem ec48820_5413_1_254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec48820_5413_1_243 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec48820_5413_1_243 e))) (ec48820_5413_1_243 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec48820_5413_1_243 e)

private theorem ec48820_5413_1_259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec48820_5413_1_243 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec48820_5413_1_254 e).1

private theorem ec48820_5413_1_286 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_249 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_249 e) → @LT.lt Real Real.instLT (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48820_5413_1_249 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48820_5413_1_249 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_249 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_249 e) → @LE.le Real Real.instLE (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48820_5413_1_249 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48820_5413_1_249 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_249 e) → @LE.le Real Real.instLE (ec48820_5413_1_249 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LE.le Real Real.instLE (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_249 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_249 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_13 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)

private theorem ec48820_5413_1_302 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_249 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_249 e) → @LE.le Real Real.instLE (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48820_5413_1_249 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48820_5413_1_249 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_249 e) → @LE.le Real Real.instLE (ec48820_5413_1_249 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LE.le Real Real.instLE (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_249 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_249 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_13 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec48820_5413_1_286 e).2.2.2.2

private theorem ec48820_5413_1_307 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec48820_5413_1_210) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec48820_5413_1_41)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec48820_5413_1_210 ec48820_5413_1_41 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))

private theorem ec48820_5413_1_360 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48820_5413_1_37 ec48820_5413_1_338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec48820_5413_1_37 ec48820_5413_1_338) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_37 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec48820_5413_1_37 ec48820_5413_1_338

private theorem ec48820_5413_1_362 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48820_5413_1_37 ec48820_5413_1_338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec48820_5413_1_37 ec48820_5413_1_338) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_37 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec48820_5413_1_37 ec48820_5413_1_338

private theorem ec48820_5413_1_363 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48820_5413_1_37 ec48820_5413_1_338 ec48820_5413_1_37 ec48820_5413_1_338 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec48820_5413_1_37 ec48820_5413_1_338

private theorem ec48820_5413_1_369 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_361 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_361 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48820_5413_1_361

private theorem ec48820_5413_1_372 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_361 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_361 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48820_5413_1_361

private theorem ec48820_5413_1_386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec48820_5413_1_214) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_45 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec48820_5413_1_214 (ec48820_5413_1_45 e) (ec48820_5413_1_20 e ec_h0) ec48820_5413_1_216

private theorem ec48820_5413_1_387 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48820_5413_1_45 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_214 (ec48820_5413_1_45 e) ec48820_5413_1_216 (ec48820_5413_1_20 e ec_h0)

private theorem ec48820_5413_1_407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48820_5413_1_46 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48820_5413_1_255 e) (ec48820_5413_1_46 e) (ec48820_5413_1_259 e) (ec48820_5413_1_21 e ec_h0)

private theorem ec48820_5413_1_414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_60 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e)

private theorem ec48820_5413_1_416 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_47 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e)

private theorem ec48820_5413_1_417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e) ec48820_5413_1_47 (ec48820_5413_1_397 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e)

private theorem ec48820_5413_1_419 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e) ec48820_5413_1_60 (ec48820_5413_1_396 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e)

private theorem ec48820_5413_1_420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_47 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e)

private theorem ec48820_5413_1_421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e)

private theorem ec48820_5413_1_422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_60 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e)

private theorem ec48820_5413_1_424 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80804) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e)

private theorem ec48820_5413_1_426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_423 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_423 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48820_5413_1_423 e)

private theorem ec48820_5413_1_428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48820_5413_1_418 e)

private theorem ec48820_5413_1_431 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) ec48820_5413_1_39) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec48820_5413_1_173 e).1 (ec48820_5413_1_387 e ec_h0)

private theorem ec48820_5413_1_456 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444 ec48820_5413_1_86 ec48820_5413_1_444 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444

private theorem ec48820_5413_1_457 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_86 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444

private theorem ec48820_5413_1_458 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444

private theorem ec48820_5413_1_459 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_86 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444

private theorem ec48820_5413_1_460 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48820_5413_1_455 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48820_5413_1_455 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48820_5413_1_455 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48820_5413_1_455

private theorem ec48820_5413_1_461 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_455 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48820_5413_1_455 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec48820_5413_1_455

private theorem ec48820_5413_1_462 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_455 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48820_5413_1_455 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48820_5413_1_455

private theorem ec48820_5413_1_463 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48820_5413_1_455

private theorem ec48820_5413_1_464 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48820_5413_1_455 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48820_5413_1_455 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48820_5413_1_455

private theorem ec48820_5413_1_466 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_455 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48820_5413_1_455

private theorem ec48820_5413_1_467 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 802640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 802640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e)

private theorem ec48820_5413_1_468 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e) ec48820_5413_1_81 (ec48820_5413_1_450 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e)

private theorem ec48820_5413_1_470 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_81 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e)

private theorem ec48820_5413_1_471 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e)

private theorem ec48820_5413_1_473 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_81 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e)

private theorem ec48820_5413_1_474 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 802640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 802640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_83 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e)

private theorem ec48820_5413_1_475 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 802640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 802640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_83 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e)

private theorem ec48820_5413_1_476 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e) ec48820_5413_1_83 (ec48820_5413_1_448 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e)

private theorem ec48820_5413_1_477 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_472 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_472 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48820_5413_1_472 e)

private theorem ec48820_5413_1_478 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_469 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_469 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_469 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48820_5413_1_469 e)

private theorem ec48820_5413_1_479 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (ec48820_5413_1_168 e) (@Max.max Real Real.instMax (ec48820_5413_1_168 e) (ec48820_5413_1_443 e))) (And (@LE.le Real Real.instLE (ec48820_5413_1_443 e) (@Max.max Real Real.instMax (ec48820_5413_1_168 e) (ec48820_5413_1_443 e))) (And (@LE.le Real Real.instLE (ec48820_5413_1_168 e) (ec48820_5413_1_443 e) → @Eq Real (@Max.max Real Real.instMax (ec48820_5413_1_168 e) (ec48820_5413_1_443 e)) (ec48820_5413_1_443 e)) (@LE.le Real Real.instLE (ec48820_5413_1_443 e) (ec48820_5413_1_168 e) → @Eq Real (@Max.max Real Real.instMax (ec48820_5413_1_168 e) (ec48820_5413_1_443 e)) (ec48820_5413_1_168 e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules (ec48820_5413_1_168 e) (ec48820_5413_1_443 e)

private theorem ec48820_5413_1_480 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_469 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_469 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48820_5413_1_469 e)

private theorem ec48820_5413_1_481 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_472 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_472 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48820_5413_1_472 e)

private theorem ec48820_5413_1_482 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_469 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_469 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_469 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48820_5413_1_469 e)

private theorem ec48820_5413_1_483 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_469 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_469 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_469 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48820_5413_1_469 e)

private theorem ec48820_5413_1_484 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_472 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_472 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_472 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48820_5413_1_472 e)

private theorem ec48820_5413_1_485 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_469 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_469 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48820_5413_1_469 e)

private theorem ec48820_5413_1_486 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_472 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_472 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_472 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48820_5413_1_472 e)

private theorem ec48820_5413_1_487 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_472 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_472 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_472 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48820_5413_1_472 e)

private theorem ec48820_5413_1_488 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_469 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_469 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48820_5413_1_469 e)

private theorem ec48820_5413_1_489 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_472 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_472 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48820_5413_1_472 e)

private theorem ec48820_5413_1_504 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec48820_5413_1_286 e).1 ((ec48820_5413_1_171 e).1 (ec48820_5413_1_407 e ec_h0)) (ec48820_5413_1_167 e ec_h0)

private theorem ec48820_5413_1_505 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48820_5413_1_37 ec48820_5413_1_338 ec48820_5413_1_12 ec48820_5413_1_116 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec48820_5413_1_37 ec48820_5413_1_338 ec48820_5413_1_12 ec48820_5413_1_229 ec48820_5413_1_116 ec48820_5413_1_363

private theorem ec48820_5413_1_514 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e) ec48820_5413_1_132 (ec48820_5413_1_511 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e)

private theorem ec48820_5413_1_515 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1640596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1640596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1640596) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e)

private theorem ec48820_5413_1_516 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1640596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1640596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1640596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_132 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e)

private theorem ec48820_5413_1_517 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1640596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1640596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1640596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_132 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e)

private theorem ec48820_5413_1_519 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_518 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_518 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_518 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48820_5413_1_518 e)

private theorem ec48820_5413_1_520 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_518 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_518 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48820_5413_1_518 e)

private theorem ec48820_5413_1_521 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_518 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_518 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_518 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48820_5413_1_518 e)

private theorem ec48820_5413_1_522 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_518 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_518 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48820_5413_1_518 e)

private theorem ec48820_5413_1_523 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_518 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_518 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_518 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48820_5413_1_518 e)

private theorem ec48820_5413_1_525 :
    @LE.le Real Real.instLE ec48820_5413_1_67 ec48820_5413_1_232 :=
  ec48820_5413_1_88 ec48820_5413_1_210 ec48820_5413_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec48820_5413_1_210 ec48820_5413_1_67 ec48820_5413_1_307) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec48820_5413_1_232 ec48820_5413_1_210 ec48820_5413_1_217)

private theorem ec48820_5413_1_528 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e) ec48820_5413_1_33 (ec48820_5413_1_349 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_421 e ec48820_5413_1_33 (ec48820_5413_1_61 e) (ec48820_5413_1_349 e) (ec48820_5413_1_417 e)

private theorem ec48820_5413_1_529 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e) ec48820_5413_1_31 (ec48820_5413_1_348 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_424 e ec48820_5413_1_31 (ec48820_5413_1_61 e) (ec48820_5413_1_348 e) (ec48820_5413_1_419 e)

private theorem ec48820_5413_1_532 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_518 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48820_5413_1_41) ec48820_5413_1_188 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_518 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48820_5413_1_41)) (Nat.mul n ec48820_5413_1_188) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_520 e ec48820_5413_1_41 ec48820_5413_1_188

private theorem ec48820_5413_1_543 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec48820_5413_1_67 (ec48820_5413_1_61 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_88 ec48820_5413_1_232 (ec48820_5413_1_61 e) ec48820_5413_1_525 (ec48820_5413_1_386 e ec_h0)

private theorem ec48820_5413_1_545 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444 ec48820_5413_1_51 ec48820_5413_1_384 :=
  ec48820_5413_1_458 ec48820_5413_1_51 ec48820_5413_1_232 ec48820_5413_1_384 ec48820_5413_1_456

private theorem ec48820_5413_1_547 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e) ec48820_5413_1_58 ec48820_5413_1_389 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_471 e ec48820_5413_1_58 (ec48820_5413_1_270 e) ec48820_5413_1_389 (ec48820_5413_1_468 e)

private theorem ec48820_5413_1_548 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e) ec48820_5413_1_50 (ec48820_5413_1_398 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_467 e ec48820_5413_1_50 ec48820_5413_1_229 (ec48820_5413_1_398 e) (ec48820_5413_1_476 e)

private theorem ec48820_5413_1_549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e) ec48820_5413_1_5 ec48820_5413_1_117 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_421 e ec48820_5413_1_5 (ec48820_5413_1_270 e) ec48820_5413_1_117 (ec48820_5413_1_528 e)

private theorem ec48820_5413_1_550 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e) ec48820_5413_1_10 (ec48820_5413_1_300 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_424 e ec48820_5413_1_10 ec48820_5413_1_41 (ec48820_5413_1_300 e) (ec48820_5413_1_529 e)

private theorem ec48820_5413_1_558 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) ec48820_5413_1_197 (ec48820_5413_1_556 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e)

private theorem ec48820_5413_1_559 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2656331146614175433140) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2656331146614175433140) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2656331146614175433140) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_197 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e)

private theorem ec48820_5413_1_561 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2656331146614175433140) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2656331146614175433140) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2656331146614175433140) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e)

private theorem ec48820_5413_1_562 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2656331146614175433140) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2656331146614175433140) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2656331146614175433140) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_197 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e)

private theorem ec48820_5413_1_563 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_560 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_560 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48820_5413_1_560 e)

private theorem ec48820_5413_1_564 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_560 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_560 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_560 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48820_5413_1_560 e)

private theorem ec48820_5413_1_565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_560 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_560 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48820_5413_1_560 e)

private theorem ec48820_5413_1_566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_560 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_560 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48820_5413_1_560 e)

private theorem ec48820_5413_1_567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_560 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_560 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48820_5413_1_560 e)

private theorem ec48820_5413_1_568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48820_5413_1_560 e)

private theorem ec48820_5413_1_569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48820_5413_1_560 e)

private theorem ec48820_5413_1_570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064744) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_184 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e)

private theorem ec48820_5413_1_571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064744) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e)

private theorem ec48820_5413_1_573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064744) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_184 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e)

private theorem ec48820_5413_1_574 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) ec48820_5413_1_184 (ec48820_5413_1_557 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e)

private theorem ec48820_5413_1_575 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_572 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_572 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48820_5413_1_572 e)

private theorem ec48820_5413_1_576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48820_5413_1_572 e)

private theorem ec48820_5413_1_577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48820_5413_1_572 e)

private theorem ec48820_5413_1_578 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_572 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_572 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48820_5413_1_572 e)

private theorem ec48820_5413_1_579 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_572 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_572 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48820_5413_1_572 e)

private theorem ec48820_5413_1_580 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444 ec48820_5413_1_35 ec48820_5413_1_257 :=
  ec48820_5413_1_458 ec48820_5413_1_35 ec48820_5413_1_229 ec48820_5413_1_257 ec48820_5413_1_545

private theorem ec48820_5413_1_581 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e) ec48820_5413_1_27 ec48820_5413_1_253 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_471 e ec48820_5413_1_27 ec48820_5413_1_229 ec48820_5413_1_253 (ec48820_5413_1_547 e)

private theorem ec48820_5413_1_582 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e) ec48820_5413_1_40 (ec48820_5413_1_352 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_467 e ec48820_5413_1_40 ec48820_5413_1_66 (ec48820_5413_1_352 e) (ec48820_5413_1_548 e)

private theorem ec48820_5413_1_585 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e) ec48820_5413_1_111 (ec48820_5413_1_502 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_515 e ec48820_5413_1_111 ec48820_5413_1_210 (ec48820_5413_1_502 e) (ec48820_5413_1_514 e)

private theorem ec48820_5413_1_587 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444 ec48820_5413_1_8 ec48820_5413_1_119 :=
  ec48820_5413_1_458 ec48820_5413_1_8 ec48820_5413_1_66 ec48820_5413_1_119 ec48820_5413_1_580

private theorem ec48820_5413_1_589 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e) ec48820_5413_1_16 ec48820_5413_1_108 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_471 e ec48820_5413_1_16 ec48820_5413_1_66 ec48820_5413_1_108 (ec48820_5413_1_581 e)

private theorem ec48820_5413_1_590 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14757395258967641298400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14757395258967641298400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14757395258967641298400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_238 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e)

private theorem ec48820_5413_1_591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) ec48820_5413_1_238 (ec48820_5413_1_588 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e)

private theorem ec48820_5413_1_592 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14757395258967641298400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14757395258967641298400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14757395258967641298400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e)

private theorem ec48820_5413_1_594 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14757395258967641298400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14757395258967641298400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14757395258967641298400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_238 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e)

private theorem ec48820_5413_1_595 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48820_5413_1_593 e)

private theorem ec48820_5413_1_596 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48820_5413_1_593 e)

private theorem ec48820_5413_1_597 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48820_5413_1_593 e)

private theorem ec48820_5413_1_598 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48820_5413_1_593 e)

private theorem ec48820_5413_1_599 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48820_5413_1_593 e)

private theorem ec48820_5413_1_600 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48820_5413_1_593 e)

private theorem ec48820_5413_1_601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48820_5413_1_593 e)

private theorem ec48820_5413_1_602 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48820_5413_1_593 e)

private theorem ec48820_5413_1_603 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e) ec48820_5413_1_1 (ec48820_5413_1_301 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_467 e ec48820_5413_1_1 ec48820_5413_1_41 (ec48820_5413_1_301 e) (ec48820_5413_1_582 e)

private theorem ec48820_5413_1_604 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e)) ec48820_5413_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_83 ec48820_5413_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_475 e ec48820_5413_1_1 ec48820_5413_1_41 (ec48820_5413_1_301 e) (ec48820_5413_1_582 e)

private theorem ec48820_5413_1_606 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec48820_5413_1_13 e) (ec48820_5413_1_168 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec48820_5413_1_13 e) ec48820_5413_1_41 (ec48820_5413_1_46 e) (ec48820_5413_1_13 e) (ec48820_5413_1_168 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec48820_5413_1_166 e) (ec48820_5413_1_13 e) (ec48820_5413_1_166 e) (ec48820_5413_1_24 e ec48820_5413_1_41 (ec48820_5413_1_166 e) ec48820_5413_1_41 (ec48820_5413_1_166 e) (ec48820_5413_1_25 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec48820_5413_1_41) (ec48820_5413_1_180 e)) (ec48820_5413_1_25 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec48820_5413_1_91 e (ec48820_5413_1_46 e)) (ec48820_5413_1_168 e) (ec48820_5413_1_288 e) (ec48820_5413_1_24 e (ec48820_5413_1_46 e) (ec48820_5413_1_166 e) (ec48820_5413_1_200 e) (ec48820_5413_1_288 e) (ec48820_5413_1_25 e) (ec48820_5413_1_56 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec48820_5413_1_46 e) (ec48820_5413_1_166 e) ec48820_5413_1_41 (ec48820_5413_1_166 e) (ec48820_5413_1_180 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec48820_5413_1_46 e) (ec48820_5413_1_13 e) (ec48820_5413_1_200 e) (ec48820_5413_1_166 e) (ec48820_5413_1_288 e) (ec48820_5413_1_56 e) (ec48820_5413_1_25 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec48820_5413_1_46 e) ec48820_5413_1_41 (ec48820_5413_1_166 e) (ec48820_5413_1_166 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec48820_5413_1_166 e))))) (ec48820_5413_1_167 e ec_h0) ((ec48820_5413_1_26 e).2 (ec48820_5413_1_407 e ec_h0))

private theorem ec48820_5413_1_607 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444) ec48820_5413_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_86 (nat_lit 1)) :=
  ec48820_5413_1_457 (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640)) ec48820_5413_1_587

private theorem ec48820_5413_1_608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e)) ec48820_5413_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_81 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_473 e (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec48820_5413_1_589 e)

private theorem ec48820_5413_1_609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e) ec48820_5413_1_82 (ec48820_5413_1_449 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_515 e ec48820_5413_1_82 ec48820_5413_1_232 (ec48820_5413_1_449 e) (ec48820_5413_1_585 e)

private theorem ec48820_5413_1_610 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e)) (ec48820_5413_1_61 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_132 ec48820_5413_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_517 e ec48820_5413_1_52 (ec48820_5413_1_61 e) (ec48820_5413_1_432 e) (ec48820_5413_1_609 e)

private theorem ec48820_5413_1_611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e) ec48820_5413_1_52 (ec48820_5413_1_432 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_515 e ec48820_5413_1_52 (ec48820_5413_1_61 e) (ec48820_5413_1_432 e) (ec48820_5413_1_609 e)

private theorem ec48820_5413_1_612 :
    @LT.lt Real Real.instLT ec48820_5413_1_239 ec48820_5413_1_63 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec48820_5413_1_37 ec48820_5413_1_338 (Nat.add ec48820_5413_1_118 ec48820_5413_1_80) ec48820_5413_1_239 ec48820_5413_1_63 (Nat.mul (nat_lit 10) ec48820_5413_1_85) (Nat.mul (nat_lit 7) ec48820_5413_1_49) (ec48820_5413_1_372 ec48820_5413_1_229 ec48820_5413_1_85 (nat_lit 10) (ec48820_5413_1_360 ec48820_5413_1_12 ec48820_5413_1_229 ec48820_5413_1_116 ec48820_5413_1_363)) (ec48820_5413_1_369 ec48820_5413_1_41 ec48820_5413_1_49 (nat_lit 7) (ec48820_5413_1_362 (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec48820_5413_1_505)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48820_5413_1_361 ec48820_5413_1_242 ec48820_5413_1_70 ec48820_5413_1_118 ec48820_5413_1_80 (ec48820_5413_1_369 ec48820_5413_1_229 ec48820_5413_1_87 (nat_lit 100) (ec48820_5413_1_362 ec48820_5413_1_12 ec48820_5413_1_229 ec48820_5413_1_116 ec48820_5413_1_363)) (ec48820_5413_1_372 ec48820_5413_1_41 ec48820_5413_1_53 (nat_lit 70) (ec48820_5413_1_360 (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec48820_5413_1_505)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec48820_5413_1_613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e)) (ec48820_5413_1_245 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_197 ec48820_5413_1_183) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_562 e ec48820_5413_1_183 (ec48820_5413_1_245 e) (ec48820_5413_1_554 e) (ec48820_5413_1_558 e)

private theorem ec48820_5413_1_614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) ec48820_5413_1_183 (ec48820_5413_1_554 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_561 e ec48820_5413_1_183 (ec48820_5413_1_245 e) (ec48820_5413_1_554 e) (ec48820_5413_1_558 e)

private theorem ec48820_5413_1_615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) ec48820_5413_1_150 (ec48820_5413_1_541 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_571 e ec48820_5413_1_150 (ec48820_5413_1_497 e) (ec48820_5413_1_541 e) (ec48820_5413_1_574 e)

private theorem ec48820_5413_1_616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e) ec48820_5413_1_38 (ec48820_5413_1_350 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_515 e ec48820_5413_1_38 ec48820_5413_1_229 (ec48820_5413_1_350 e) (ec48820_5413_1_611 e)

private theorem ec48820_5413_1_617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e) ec48820_5413_1_0 (ec48820_5413_1_297 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_515 e ec48820_5413_1_0 ec48820_5413_1_41 (ec48820_5413_1_297 e) (ec48820_5413_1_616 e)

private theorem ec48820_5413_1_618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48820_5413_1_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_132 ec48820_5413_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_516 e ec48820_5413_1_0 ec48820_5413_1_41 (ec48820_5413_1_297 e) (ec48820_5413_1_616 e)

private theorem ec48820_5413_1_619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) ec48820_5413_1_220 (ec48820_5413_1_586 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_592 e ec48820_5413_1_220 (ec48820_5413_1_195 e) (ec48820_5413_1_586 e) (ec48820_5413_1_591 e)

private theorem ec48820_5413_1_620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) ec48820_5413_1_135 (ec48820_5413_1_536 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_571 e ec48820_5413_1_135 (ec48820_5413_1_317 e) (ec48820_5413_1_536 e) (ec48820_5413_1_615 e)

private theorem ec48820_5413_1_621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) ec48820_5413_1_153 (ec48820_5413_1_542 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_561 e ec48820_5413_1_153 (ec48820_5413_1_385 e) (ec48820_5413_1_542 e) (ec48820_5413_1_614 e)

private theorem ec48820_5413_1_622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) ec48820_5413_1_101 (ec48820_5413_1_527 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_571 e ec48820_5413_1_101 (ec48820_5413_1_168 e) (ec48820_5413_1_527 e) (ec48820_5413_1_620 e)

private theorem ec48820_5413_1_623 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) ec48820_5413_1_138 (ec48820_5413_1_526 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_561 e ec48820_5413_1_138 (ec48820_5413_1_415 e) (ec48820_5413_1_526 e) (ec48820_5413_1_621 e)

private theorem ec48820_5413_1_624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e)) (ec48820_5413_1_65 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_238 ec48820_5413_1_203) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_594 e ec48820_5413_1_203 (ec48820_5413_1_65 e) (ec48820_5413_1_584 e) (ec48820_5413_1_619 e)

private theorem ec48820_5413_1_625 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) ec48820_5413_1_203 (ec48820_5413_1_584 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_592 e ec48820_5413_1_203 (ec48820_5413_1_65 e) (ec48820_5413_1_584 e) (ec48820_5413_1_619 e)

private theorem ec48820_5413_1_626 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) ec48820_5413_1_89 (ec48820_5413_1_512 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_571 e ec48820_5413_1_89 (ec48820_5413_1_13 e) (ec48820_5413_1_512 e) (ec48820_5413_1_622 e)

private theorem ec48820_5413_1_627 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) ec48820_5413_1_114 (ec48820_5413_1_440 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_561 e ec48820_5413_1_114 (ec48820_5413_1_443 e) (ec48820_5413_1_440 e) (ec48820_5413_1_623 e)

private theorem ec48820_5413_1_628 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) ec48820_5413_1_90 (ec48820_5413_1_399 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_561 e ec48820_5413_1_90 (ec48820_5413_1_98 e) (ec48820_5413_1_399 e) (ec48820_5413_1_627 e)

private theorem ec48820_5413_1_629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e)) (ec48820_5413_1_491 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_184 ec48820_5413_1_55) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_570 e ec48820_5413_1_55 (ec48820_5413_1_491 e) (ec48820_5413_1_380 e) (ec48820_5413_1_626 e)

private theorem ec48820_5413_1_630 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) ec48820_5413_1_55 (ec48820_5413_1_380 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_571 e ec48820_5413_1_55 (ec48820_5413_1_491 e) (ec48820_5413_1_380 e) (ec48820_5413_1_626 e)

private theorem ec48820_5413_1_631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) ec48820_5413_1_174 (ec48820_5413_1_583 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_592 e ec48820_5413_1_174 (ec48820_5413_1_34 e) (ec48820_5413_1_583 e) (ec48820_5413_1_625 e)

private theorem ec48820_5413_1_632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) ec48820_5413_1_57 (ec48820_5413_1_315 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_561 e ec48820_5413_1_57 (ec48820_5413_1_168 e) (ec48820_5413_1_315 e) (ec48820_5413_1_628 e)

private theorem ec48820_5413_1_633 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) ec48820_5413_1_29 ec48820_5413_1_334 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_571 e ec48820_5413_1_29 (ec48820_5413_1_45 e) ec48820_5413_1_334 (ec48820_5413_1_630 e)

private theorem ec48820_5413_1_634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) ec48820_5413_1_36 (ec48820_5413_1_230 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_561 e ec48820_5413_1_36 (ec48820_5413_1_13 e) (ec48820_5413_1_230 e) (ec48820_5413_1_632 e)

private theorem ec48820_5413_1_635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) ec48820_5413_1_3 ec48820_5413_1_106 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_571 e ec48820_5413_1_3 ec48820_5413_1_214 ec48820_5413_1_106 (ec48820_5413_1_633 e)

private theorem ec48820_5413_1_636 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) ec48820_5413_1_155 (ec48820_5413_1_551 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_592 e ec48820_5413_1_155 (ec48820_5413_1_492 e) (ec48820_5413_1_551 e) (ec48820_5413_1_631 e)

private theorem ec48820_5413_1_637 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e)) (ec48820_5413_1_45 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_197 ec48820_5413_1_9) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_562 e ec48820_5413_1_9 (ec48820_5413_1_45 e) ec48820_5413_1_100 (ec48820_5413_1_634 e)

private theorem ec48820_5413_1_638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) ec48820_5413_1_9 ec48820_5413_1_100 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_561 e ec48820_5413_1_9 (ec48820_5413_1_45 e) ec48820_5413_1_100 (ec48820_5413_1_634 e)

private theorem ec48820_5413_1_639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e)) ec48820_5413_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_184 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_570 e (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064744)) (ec48820_5413_1_635 e)

private theorem ec48820_5413_1_640 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48820_5413_1_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_197 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_559 e (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2656331146614175433140)) (ec48820_5413_1_638 e)

private theorem ec48820_5413_1_641 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) ec48820_5413_1_124 (ec48820_5413_1_546 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_592 e ec48820_5413_1_124 (ec48820_5413_1_274 e) (ec48820_5413_1_546 e) (ec48820_5413_1_636 e)

private theorem ec48820_5413_1_642 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) ec48820_5413_1_120 (ec48820_5413_1_540 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_592 e ec48820_5413_1_120 ec48820_5413_1_229 (ec48820_5413_1_540 e) (ec48820_5413_1_641 e)

private theorem ec48820_5413_1_643 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) ec48820_5413_1_76 (ec48820_5413_1_534 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_592 e ec48820_5413_1_76 (ec48820_5413_1_332 e) (ec48820_5413_1_534 e) (ec48820_5413_1_642 e)

private theorem ec48820_5413_1_644 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) ec48820_5413_1_59 (ec48820_5413_1_435 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_592 e ec48820_5413_1_59 (ec48820_5413_1_499 e) (ec48820_5413_1_435 e) (ec48820_5413_1_643 e)

private theorem ec48820_5413_1_645 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) ec48820_5413_1_28 (ec48820_5413_1_355 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_592 e ec48820_5413_1_28 (ec48820_5413_1_243 e) (ec48820_5413_1_355 e) (ec48820_5413_1_644 e)

private theorem ec48820_5413_1_646 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) ec48820_5413_1_2 (ec48820_5413_1_304 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_592 e ec48820_5413_1_2 ec48820_5413_1_41 (ec48820_5413_1_304 e) (ec48820_5413_1_645 e)

private theorem ec48820_5413_1_647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e)) ec48820_5413_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_238 ec48820_5413_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_594 e ec48820_5413_1_2 ec48820_5413_1_41 (ec48820_5413_1_304 e) (ec48820_5413_1_645 e)

private theorem ec48820_5413_1_648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec48820_5413_1_69 ec48820_5413_1_214 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_226 ec48820_5413_1_227) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_578 e ec48820_5413_1_69 ec48820_5413_1_214 ec48820_5413_1_226 ec48820_5413_1_227 (ec48820_5413_1_579 e ec48820_5413_1_41 ec48820_5413_1_209 (nat_lit 18446744073709551616) (ec48820_5413_1_573 e (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064744)) (ec48820_5413_1_635 e))) (ec48820_5413_1_570 e ec48820_5413_1_3 ec48820_5413_1_214 ec48820_5413_1_106 (ec48820_5413_1_633 e))

private theorem ec48820_5413_1_649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec48820_5413_1_443 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_415 e) (ec48820_5413_1_98 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_305 ec48820_5413_1_410) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_565 e (ec48820_5413_1_443 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_415 e) (ec48820_5413_1_98 e)) ec48820_5413_1_305 ec48820_5413_1_410 (ec48820_5413_1_559 e ec48820_5413_1_114 (ec48820_5413_1_443 e) (ec48820_5413_1_440 e) (ec48820_5413_1_623 e)) (ec48820_5413_1_564 e (ec48820_5413_1_415 e) (ec48820_5413_1_98 e) ec48820_5413_1_322 ec48820_5413_1_290 (ec48820_5413_1_562 e ec48820_5413_1_138 (ec48820_5413_1_415 e) (ec48820_5413_1_526 e) (ec48820_5413_1_621 e)) (ec48820_5413_1_562 e ec48820_5413_1_90 (ec48820_5413_1_98 e) (ec48820_5413_1_399 e) (ec48820_5413_1_627 e)))

private theorem ec48820_5413_1_650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec48820_5413_1_415 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_45 e) (ec48820_5413_1_385 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_323 ec48820_5413_1_403) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_565 e (ec48820_5413_1_415 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_45 e) (ec48820_5413_1_385 e)) ec48820_5413_1_323 ec48820_5413_1_403 (ec48820_5413_1_559 e ec48820_5413_1_138 (ec48820_5413_1_415 e) (ec48820_5413_1_526 e) (ec48820_5413_1_621 e)) (ec48820_5413_1_564 e (ec48820_5413_1_45 e) (ec48820_5413_1_385 e) ec48820_5413_1_235 ec48820_5413_1_329 (ec48820_5413_1_637 e) (ec48820_5413_1_562 e ec48820_5413_1_153 (ec48820_5413_1_385 e) (ec48820_5413_1_542 e) (ec48820_5413_1_614 e)))

private theorem ec48820_5413_1_651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.mul (Nat.succ (nat_lit 99)) ec48820_5413_1_445) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_601 e ec48820_5413_1_445 Bool.false (nat_lit 99) (ec48820_5413_1_600 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec48820_5413_1_65 e)) (ec48820_5413_1_274 e) ec48820_5413_1_364 ec48820_5413_1_339 (ec48820_5413_1_597 e (ec48820_5413_1_65 e) ec48820_5413_1_357 (nat_lit 3) (ec48820_5413_1_590 e ec48820_5413_1_203 (ec48820_5413_1_65 e) (ec48820_5413_1_584 e) (ec48820_5413_1_619 e))) (ec48820_5413_1_594 e ec48820_5413_1_124 (ec48820_5413_1_274 e) (ec48820_5413_1_546 e) (ec48820_5413_1_636 e)) (ec48820_5413_1_171 e).2.1)

private theorem ec48820_5413_1_652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.mul (Nat.succ (nat_lit 99)) ec48820_5413_1_506) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_601 e ec48820_5413_1_506 Bool.false (nat_lit 99) (ec48820_5413_1_602 e (ec48820_5413_1_195 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_65 e) (ec48820_5413_1_34 e)) ec48820_5413_1_365 ec48820_5413_1_446 (ec48820_5413_1_590 e ec48820_5413_1_220 (ec48820_5413_1_195 e) (ec48820_5413_1_586 e) (ec48820_5413_1_591 e)) (ec48820_5413_1_596 e (ec48820_5413_1_65 e) (ec48820_5413_1_34 e) ec48820_5413_1_358 ec48820_5413_1_354 (ec48820_5413_1_624 e) (ec48820_5413_1_594 e ec48820_5413_1_174 (ec48820_5413_1_34 e) (ec48820_5413_1_583 e) (ec48820_5413_1_625 e))) ((ec48820_5413_1_110 e).2.2.2.2.2.2.2.2.2.2.1 ((ec48820_5413_1_110 e).1 (ec48820_5413_1_407 e ec_h0) (ec48820_5413_1_167 e ec_h0))))

private theorem ec48820_5413_1_653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_323 ec48820_5413_1_403) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_650 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec48820_5413_1_45 e) (ec48820_5413_1_385 e))

private theorem ec48820_5413_1_654 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_305 ec48820_5413_1_410) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_649 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec48820_5413_1_415 e) (ec48820_5413_1_77 e))

private theorem ec48820_5413_1_655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_41 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add (nat_lit 0) ec48820_5413_1_280) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_598 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_41 (nat_lit 0) ec48820_5413_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48820_5413_1_593 e)) (ec48820_5413_1_647 e)

private theorem ec48820_5413_1_656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add (nat_lit 0) ec48820_5413_1_280) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_655 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec48820_5413_1_657 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) (ec48820_5413_1_243 e) ec48820_5413_1_292 → @LT.lt Real Real.instLT ec48820_5413_1_69 (ec48820_5413_1_243 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_289 ec48820_5413_1_292) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_598 e ec48820_5413_1_69 (ec48820_5413_1_243 e) ec48820_5413_1_289 ec48820_5413_1_292 (ec48820_5413_1_597 e ec48820_5413_1_41 ec48820_5413_1_278 (nat_lit 18446744073709551616) (ec48820_5413_1_590 e ec48820_5413_1_2 ec48820_5413_1_41 (ec48820_5413_1_304 e) (ec48820_5413_1_645 e)))

private theorem ec48820_5413_1_658 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) ec48820_5413_1_275 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_374 ec48820_5413_1_275) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_569 e ec48820_5413_1_374 ec48820_5413_1_275 Bool.false Bool.true (ec48820_5413_1_563 e ec48820_5413_1_41 (ec48820_5413_1_13 e) ec48820_5413_1_218 ec48820_5413_1_260 (ec48820_5413_1_640 e) (ec48820_5413_1_562 e ec48820_5413_1_36 (ec48820_5413_1_13 e) (ec48820_5413_1_230 e) (ec48820_5413_1_632 e)) (ec48820_5413_1_23 e ec_h0))

private theorem ec48820_5413_1_659 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) (ec48820_5413_1_65 e) ec48820_5413_1_358 → @LE.le Real Real.instLE (ec48820_5413_1_276 e) (ec48820_5413_1_65 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_265 ec48820_5413_1_358) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48820_5413_1_593 e) (ec48820_5413_1_276 e) (ec48820_5413_1_65 e) ec48820_5413_1_265 ec48820_5413_1_358 (ec48820_5413_1_590 e (nat_lit 1) (ec48820_5413_1_276 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14757395258967641298400)) (ec48820_5413_1_646 e))

private theorem ec48820_5413_1_660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) (ec48820_5413_1_332 e) ec48820_5413_1_318 → @Eq Real (ec48820_5413_1_332 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_274 e) (ec48820_5413_1_34 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_442 ec48820_5413_1_318) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_600 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_274 e) (ec48820_5413_1_34 e)) (ec48820_5413_1_332 e) ec48820_5413_1_442 ec48820_5413_1_318 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48820_5413_1_593 e) (ec48820_5413_1_274 e) (ec48820_5413_1_34 e) ec48820_5413_1_337 ec48820_5413_1_351 (ec48820_5413_1_590 e ec48820_5413_1_124 (ec48820_5413_1_274 e) (ec48820_5413_1_546 e) (ec48820_5413_1_636 e)) (ec48820_5413_1_590 e ec48820_5413_1_174 (ec48820_5413_1_34 e) (ec48820_5413_1_583 e) (ec48820_5413_1_625 e)))

private theorem ec48820_5413_1_661 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) ec48820_5413_1_438 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_454 ec48820_5413_1_438) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_569 e ec48820_5413_1_454 ec48820_5413_1_438 Bool.false Bool.false (ec48820_5413_1_653 e)

private theorem ec48820_5413_1_662 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec48820_5413_1_497 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_491 e) ec48820_5413_1_41) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_320 ec48820_5413_1_371) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48820_5413_1_572 e) (ec48820_5413_1_497 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_491 e) ec48820_5413_1_41) ec48820_5413_1_320 ec48820_5413_1_371 (ec48820_5413_1_573 e ec48820_5413_1_150 (ec48820_5413_1_497 e) (ec48820_5413_1_541 e) (ec48820_5413_1_574 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48820_5413_1_572 e) (ec48820_5413_1_491 e) ec48820_5413_1_41 ec48820_5413_1_267 ec48820_5413_1_205 (ec48820_5413_1_629 e) (ec48820_5413_1_639 e))

private theorem ec48820_5413_1_663 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_320 ec48820_5413_1_371) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_662 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec48820_5413_1_491 e) ec48820_5413_1_41)

private theorem ec48820_5413_1_664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.mul (Nat.succ (nat_lit 3689348814741910323129)) ec48820_5413_1_294) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_601 e ec48820_5413_1_294 Bool.true (nat_lit 3689348814741910323129) (ec48820_5413_1_656 e)

private theorem ec48820_5413_1_665 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) ec48820_5413_1_434 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_451 ec48820_5413_1_434) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_599 e ec48820_5413_1_451 ec48820_5413_1_434 Bool.false Bool.false (ec48820_5413_1_651 e)

private theorem ec48820_5413_1_666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) ec48820_5413_1_531 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_507 ec48820_5413_1_531) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_599 e ec48820_5413_1_507 ec48820_5413_1_531 Bool.false Bool.true (ec48820_5413_1_652 e ec_h0)

private theorem ec48820_5413_1_667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec48820_5413_1_316 (ec48820_5413_1_270 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e) (Nat.add ec48820_5413_1_392 ec48820_5413_1_383) ec48820_5413_1_316 (ec48820_5413_1_270 e) (Nat.add ec48820_5413_1_130 ec48820_5413_1_182) (ec48820_5413_1_99 ec48820_5413_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48820_5413_1_469 e) ec48820_5413_1_66 ec48820_5413_1_237 ec48820_5413_1_130 ec48820_5413_1_182 (ec48820_5413_1_473 e ec48820_5413_1_16 ec48820_5413_1_66 ec48820_5413_1_108 (ec48820_5413_1_581 e)) (ec48820_5413_1_488 e ec48820_5413_1_229 ec48820_5413_1_147 (nat_lit 64) (ec48820_5413_1_473 e ec48820_5413_1_27 ec48820_5413_1_229 ec48820_5413_1_253 (ec48820_5413_1_547 e)))) (ec48820_5413_1_470 e ec48820_5413_1_58 (ec48820_5413_1_270 e) ec48820_5413_1_389 (ec48820_5413_1_468 e)) (nat_lit 9) ((by decide +kernel)) (ec48820_5413_1_482 e ec48820_5413_1_392 ec48820_5413_1_383 Bool.true Bool.true (ec48820_5413_1_482 e ec48820_5413_1_194 ec48820_5413_1_327 Bool.false Bool.true (ec48820_5413_1_485 e ec48820_5413_1_164 Bool.false (nat_lit 9) (ec48820_5413_1_483 e ec48820_5413_1_66 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_128 (nat_lit 0) (ec48820_5413_1_470 e ec48820_5413_1_16 ec48820_5413_1_66 ec48820_5413_1_108 (ec48820_5413_1_581 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48820_5413_1_469 e)) ec48820_5413_1_121)) (ec48820_5413_1_485 e ec48820_5413_1_312 Bool.true (nat_lit 63) (ec48820_5413_1_478 e ec48820_5413_1_239 ec48820_5413_1_63 ec48820_5413_1_178 ec48820_5413_1_127 (ec48820_5413_1_480 e ec48820_5413_1_229 ec48820_5413_1_160 (nat_lit 10) (ec48820_5413_1_470 e ec48820_5413_1_27 ec48820_5413_1_229 ec48820_5413_1_253 (ec48820_5413_1_547 e))) (ec48820_5413_1_488 e ec48820_5413_1_41 ec48820_5413_1_115 (nat_lit 7) (ec48820_5413_1_608 e)) ec48820_5413_1_612))) (ec48820_5413_1_482 e ec48820_5413_1_325 ec48820_5413_1_169 Bool.false Bool.true (ec48820_5413_1_485 e ec48820_5413_1_311 Bool.false (nat_lit 9) (ec48820_5413_1_483 e ec48820_5413_1_72 (ec48820_5413_1_270 e) ec48820_5413_1_144 ec48820_5413_1_181 (ec48820_5413_1_480 e ec48820_5413_1_41 ec48820_5413_1_105 (nat_lit 100000) (ec48820_5413_1_470 e (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec48820_5413_1_589 e))) (ec48820_5413_1_473 e ec48820_5413_1_58 (ec48820_5413_1_270 e) ec48820_5413_1_389 (ec48820_5413_1_468 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e) (Nat.add ec48820_5413_1_285 ec48820_5413_1_277) ec48820_5413_1_72 (ec48820_5413_1_270 e) (Nat.mul (nat_lit 100000) ec48820_5413_1_79) (ec48820_5413_1_64 ec48820_5413_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48820_5413_1_423 e) ec48820_5413_1_41 ec48820_5413_1_79 (nat_lit 100000) (ec48820_5413_1_416 e (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec48820_5413_1_549 e))) (ec48820_5413_1_420 e ec48820_5413_1_5 (ec48820_5413_1_270 e) ec48820_5413_1_117 (ec48820_5413_1_528 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48820_5413_1_423 e) ec48820_5413_1_285 ec48820_5413_1_277 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48820_5413_1_423 e) ec48820_5413_1_264 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48820_5413_1_423 e) ec48820_5413_1_67 (ec48820_5413_1_61 e) ec48820_5413_1_113 ec48820_5413_1_131 (ec48820_5413_1_426 e ec48820_5413_1_41 ec48820_5413_1_78 (nat_lit 100) (ec48820_5413_1_420 e (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec48820_5413_1_549 e))) (ec48820_5413_1_416 e ec48820_5413_1_33 (ec48820_5413_1_61 e) (ec48820_5413_1_349 e) (ec48820_5413_1_417 e)) (ec48820_5413_1_543 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48820_5413_1_423 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec48820_5413_1_61 e)) (ec48820_5413_1_270 e) ec48820_5413_1_151 ec48820_5413_1_103 (ec48820_5413_1_426 e (ec48820_5413_1_61 e) ec48820_5413_1_129 (nat_lit 1000) (ec48820_5413_1_420 e ec48820_5413_1_33 (ec48820_5413_1_61 e) (ec48820_5413_1_349 e) (ec48820_5413_1_417 e))) (ec48820_5413_1_416 e ec48820_5413_1_5 (ec48820_5413_1_270 e) ec48820_5413_1_117 (ec48820_5413_1_528 e)) (ec48820_5413_1_172 e).2.1))))) (ec48820_5413_1_485 e ec48820_5413_1_133 Bool.true (nat_lit 999551) (ec48820_5413_1_478 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_41 (nat_lit 0) ec48820_5413_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48820_5413_1_469 e)) (ec48820_5413_1_608 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec48820_5413_1_668 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec48820_5413_1_316 (ec48820_5413_1_272 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e) (Nat.add ec48820_5413_1_406 ec48820_5413_1_378) ec48820_5413_1_316 (ec48820_5413_1_272 e) (Nat.add ec48820_5413_1_148 ec48820_5413_1_207) (ec48820_5413_1_97 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48820_5413_1_472 e) ec48820_5413_1_66 ec48820_5413_1_237 ec48820_5413_1_148 ec48820_5413_1_207 (ec48820_5413_1_475 e ec48820_5413_1_40 ec48820_5413_1_66 (ec48820_5413_1_352 e) (ec48820_5413_1_548 e)) (ec48820_5413_1_481 e ec48820_5413_1_229 ec48820_5413_1_176 (nat_lit 64) (ec48820_5413_1_475 e ec48820_5413_1_50 ec48820_5413_1_229 (ec48820_5413_1_398 e) (ec48820_5413_1_476 e)))) (ec48820_5413_1_474 e (nat_lit 1) (ec48820_5413_1_272 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 802640)) (ec48820_5413_1_603 e)) (nat_lit 9) ((by decide +kernel)) (ec48820_5413_1_487 e ec48820_5413_1_406 ec48820_5413_1_378 Bool.true Bool.true (ec48820_5413_1_487 e ec48820_5413_1_212 ec48820_5413_1_342 Bool.false Bool.true (ec48820_5413_1_477 e ec48820_5413_1_177 Bool.false (nat_lit 9) (ec48820_5413_1_486 e ec48820_5413_1_66 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_162 (nat_lit 0) (ec48820_5413_1_474 e ec48820_5413_1_40 ec48820_5413_1_66 (ec48820_5413_1_352 e) (ec48820_5413_1_548 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48820_5413_1_472 e)) ec48820_5413_1_121)) (ec48820_5413_1_477 e ec48820_5413_1_331 Bool.true (nat_lit 63) (ec48820_5413_1_484 e ec48820_5413_1_239 ec48820_5413_1_63 ec48820_5413_1_198 ec48820_5413_1_154 (ec48820_5413_1_489 e ec48820_5413_1_229 ec48820_5413_1_179 (nat_lit 10) (ec48820_5413_1_474 e ec48820_5413_1_50 ec48820_5413_1_229 (ec48820_5413_1_398 e) (ec48820_5413_1_476 e))) (ec48820_5413_1_481 e ec48820_5413_1_41 ec48820_5413_1_143 (nat_lit 7) (ec48820_5413_1_604 e)) ec48820_5413_1_612))) (ec48820_5413_1_487 e ec48820_5413_1_299 ec48820_5413_1_193 Bool.false Bool.true (ec48820_5413_1_477 e ec48820_5413_1_282 Bool.false (nat_lit 9) (ec48820_5413_1_486 e ec48820_5413_1_71 (ec48820_5413_1_272 e) ec48820_5413_1_152 ec48820_5413_1_102 (ec48820_5413_1_489 e ec48820_5413_1_41 ec48820_5413_1_134 (nat_lit 20000) (ec48820_5413_1_474 e ec48820_5413_1_1 ec48820_5413_1_41 (ec48820_5413_1_301 e) (ec48820_5413_1_582 e))) (ec48820_5413_1_475 e (nat_lit 1) (ec48820_5413_1_272 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 802640)) (ec48820_5413_1_603 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e) (Nat.add ec48820_5413_1_298 ec48820_5413_1_266) ec48820_5413_1_71 (ec48820_5413_1_272 e) (Nat.mul (nat_lit 20000) ec48820_5413_1_112) (ec48820_5413_1_68 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48820_5413_1_418 e) ec48820_5413_1_41 ec48820_5413_1_112 (nat_lit 20000) (ec48820_5413_1_414 e ec48820_5413_1_10 ec48820_5413_1_41 (ec48820_5413_1_300 e) (ec48820_5413_1_529 e))) (ec48820_5413_1_422 e (nat_lit 1) (ec48820_5413_1_272 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80804)) (ec48820_5413_1_550 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48820_5413_1_418 e) ec48820_5413_1_298 ec48820_5413_1_266 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48820_5413_1_418 e) ec48820_5413_1_281 Bool.false (nat_lit 199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48820_5413_1_418 e) ec48820_5413_1_67 (ec48820_5413_1_61 e) ec48820_5413_1_126 ec48820_5413_1_139 (ec48820_5413_1_428 e ec48820_5413_1_41 ec48820_5413_1_104 (nat_lit 100) (ec48820_5413_1_422 e ec48820_5413_1_10 ec48820_5413_1_41 (ec48820_5413_1_300 e) (ec48820_5413_1_529 e))) (ec48820_5413_1_414 e ec48820_5413_1_31 (ec48820_5413_1_61 e) (ec48820_5413_1_348 e) (ec48820_5413_1_419 e)) (ec48820_5413_1_543 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48820_5413_1_418 e) (ec48820_5413_1_94 e) (ec48820_5413_1_272 e) ec48820_5413_1_156 ec48820_5413_1_84 (ec48820_5413_1_428 e (ec48820_5413_1_61 e) ec48820_5413_1_137 (nat_lit 200) (ec48820_5413_1_422 e ec48820_5413_1_31 (ec48820_5413_1_61 e) (ec48820_5413_1_348 e) (ec48820_5413_1_419 e))) (ec48820_5413_1_414 e (nat_lit 1) (ec48820_5413_1_272 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80804)) (ec48820_5413_1_550 e)) (ec48820_5413_1_189 e)))))) (ec48820_5413_1_477 e ec48820_5413_1_158 Bool.true (nat_lit 199551) (ec48820_5413_1_484 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_41 (nat_lit 0) ec48820_5413_1_143 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48820_5413_1_472 e)) (ec48820_5413_1_604 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec48820_5413_1_669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48820_5413_1_243 e) ec48820_5413_1_69 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48820_5413_1_243 e) ec48820_5413_1_69) (ec48820_5413_1_270 e) ec48820_5413_1_316 (ec48820_5413_1_42 (ec48820_5413_1_243 e) ec48820_5413_1_41 ((ec48820_5413_1_172 e).1 (ec48820_5413_1_387 e ec_h0))) (ec48820_5413_1_667 e ec_h0)

private theorem ec48820_5413_1_670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec48820_5413_1_69 (ec48820_5413_1_243 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec48820_5413_1_243 e) ec48820_5413_1_69 (ec48820_5413_1_669 e ec_h0)

private theorem ec48820_5413_1_671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) ec48820_5413_1_394 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_441 ec48820_5413_1_394) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_577 e ec48820_5413_1_441 ec48820_5413_1_394 Bool.false Bool.false (ec48820_5413_1_663 e)

private theorem ec48820_5413_1_672 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48820_5413_1_245 e) ec48820_5413_1_69 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48820_5413_1_245 e) ec48820_5413_1_69) (ec48820_5413_1_272 e) ec48820_5413_1_316 (ec48820_5413_1_42 (ec48820_5413_1_245 e) ec48820_5413_1_41 (ec48820_5413_1_431 e ec_h0)) (ec48820_5413_1_668 e ec_h0)

private theorem ec48820_5413_1_673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec48820_5413_1_69 (ec48820_5413_1_245 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec48820_5413_1_245 e) ec48820_5413_1_69 (ec48820_5413_1_672 e ec_h0)

private theorem ec48820_5413_1_674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_492 e) ec48820_5413_1_247) (Nat.add ec48820_5413_1_344 ec48820_5413_1_335) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_596 e (ec48820_5413_1_492 e) ec48820_5413_1_247 ec48820_5413_1_344 ec48820_5413_1_335 (ec48820_5413_1_594 e ec48820_5413_1_155 (ec48820_5413_1_492 e) (ec48820_5413_1_551 e) (ec48820_5413_1_631 e)) (ec48820_5413_1_595 e ec48820_5413_1_229 ec48820_5413_1_330 (nat_lit 1) (ec48820_5413_1_594 e ec48820_5413_1_120 ec48820_5413_1_229 (ec48820_5413_1_540 e) (ec48820_5413_1_641 e)))

private theorem ec48820_5413_1_675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_404 ec48820_5413_1_401) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_577 e ec48820_5413_1_404 ec48820_5413_1_401 Bool.false Bool.false (ec48820_5413_1_575 e (ec48820_5413_1_317 e) (ec48820_5413_1_13 e) ec48820_5413_1_306 ec48820_5413_1_284 (ec48820_5413_1_573 e ec48820_5413_1_135 (ec48820_5413_1_317 e) (ec48820_5413_1_536 e) (ec48820_5413_1_615 e)) (ec48820_5413_1_570 e ec48820_5413_1_89 (ec48820_5413_1_13 e) (ec48820_5413_1_512 e) (ec48820_5413_1_622 e)) (@OAI.NumberTheory.Transcendence.Mobile.Layout.s_le_ell e ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48820_5413_1_572 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec48820_5413_1_45 e)) (ec48820_5413_1_317 e) ec48820_5413_1_262 ec48820_5413_1_313 (ec48820_5413_1_579 e (ec48820_5413_1_45 e) ec48820_5413_1_241 (nat_lit 10) (ec48820_5413_1_573 e ec48820_5413_1_29 (ec48820_5413_1_45 e) ec48820_5413_1_334 (ec48820_5413_1_630 e))) (ec48820_5413_1_570 e ec48820_5413_1_135 (ec48820_5413_1_317 e) (ec48820_5413_1_536 e) (ec48820_5413_1_615 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec48820_5413_1_317 e) (ec48820_5413_1_45 e) Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec48820_5413_1_206 (ec48820_5413_1_45 e) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))

private theorem ec48820_5413_1_676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec48820_5413_1_276 e) (ec48820_5413_1_65 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_265 ec48820_5413_1_358) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_659 e (ec48820_5413_1_624 e)

private theorem ec48820_5413_1_677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_265 ec48820_5413_1_358) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_676 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec48820_5413_1_255 e) (ec48820_5413_1_46 e) (ec48820_5413_1_21 e ec_h0) (ec48820_5413_1_259 e))

private theorem ec48820_5413_1_678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.mul (Nat.succ (nat_lit 199)) ec48820_5413_1_433) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_601 e ec48820_5413_1_433 Bool.false (nat_lit 199) (ec48820_5413_1_677 e ec_h0)

private theorem ec48820_5413_1_679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_454 ec48820_5413_1_438) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_661 e (ec48820_5413_1_565 e (ec48820_5413_1_385 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec48820_5413_1_245 e))) ec48820_5413_1_328 ec48820_5413_1_343 (ec48820_5413_1_559 e ec48820_5413_1_153 (ec48820_5413_1_385 e) (ec48820_5413_1_542 e) (ec48820_5413_1_614 e)) (ec48820_5413_1_567 e (ec48820_5413_1_245 e) ec48820_5413_1_341 (nat_lit 100) (ec48820_5413_1_559 e ec48820_5413_1_183 (ec48820_5413_1_245 e) (ec48820_5413_1_554 e) (ec48820_5413_1_558 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec48820_5413_1_385 e) (ec48820_5413_1_245 e) Bool.true (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec48820_5413_1_231 (ec48820_5413_1_245 e) Bool.true (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec48820_5413_1_210 Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))))))

private theorem ec48820_5413_1_680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) ec48820_5413_1_530 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_524 ec48820_5413_1_530) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_569 e ec48820_5413_1_524 ec48820_5413_1_530 Bool.false Bool.true (ec48820_5413_1_679 e)

private theorem ec48820_5413_1_681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_376 ec48820_5413_1_252) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_577 e ec48820_5413_1_376 ec48820_5413_1_252 Bool.false Bool.true (ec48820_5413_1_576 e ec48820_5413_1_368 Bool.false (nat_lit 9) (ec48820_5413_1_575 e ec48820_5413_1_214 (ec48820_5413_1_45 e) ec48820_5413_1_222 ec48820_5413_1_250 (ec48820_5413_1_573 e ec48820_5413_1_3 ec48820_5413_1_214 ec48820_5413_1_106 (ec48820_5413_1_633 e)) (ec48820_5413_1_570 e ec48820_5413_1_29 (ec48820_5413_1_45 e) ec48820_5413_1_334 (ec48820_5413_1_630 e)) (ec48820_5413_1_20 e ec_h0))) (ec48820_5413_1_576 e ec48820_5413_1_225 Bool.true (nat_lit 184467440737095516158) (ec48820_5413_1_578 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_41 (nat_lit 0) ec48820_5413_1_205 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48820_5413_1_572 e)) (ec48820_5413_1_639 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec48820_5413_1_682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec48820_5413_1_332 e) (ec48820_5413_1_499 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_319 ec48820_5413_1_303) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_598 e (ec48820_5413_1_332 e) (ec48820_5413_1_499 e) ec48820_5413_1_319 ec48820_5413_1_303 (ec48820_5413_1_590 e ec48820_5413_1_76 (ec48820_5413_1_332 e) (ec48820_5413_1_534 e) (ec48820_5413_1_642 e)) (ec48820_5413_1_594 e ec48820_5413_1_59 (ec48820_5413_1_499 e) (ec48820_5413_1_435 e) (ec48820_5413_1_643 e))

private theorem ec48820_5413_1_683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) ec48820_5413_1_501 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_436 ec48820_5413_1_501) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_577 e ec48820_5413_1_436 ec48820_5413_1_501 Bool.true Bool.false (ec48820_5413_1_681 e ec_h0)

private theorem ec48820_5413_1_684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_374 ec48820_5413_1_275) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_658 e ec_h0 (ec48820_5413_1_568 e ec48820_5413_1_240 Bool.true (nat_lit 664082786653543858176) (ec48820_5413_1_566 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_41 (nat_lit 0) ec48820_5413_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48820_5413_1_560 e)) (ec48820_5413_1_562 e (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2656331146614175433140)) (ec48820_5413_1_638 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec48820_5413_1_685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_518 e) (Nat.add ec48820_5413_1_498 ec48820_5413_1_509) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_523 e ec48820_5413_1_498 ec48820_5413_1_509 Bool.true Bool.false (ec48820_5413_1_523 e ec48820_5413_1_377 ec48820_5413_1_413 Bool.false Bool.true (ec48820_5413_1_522 e ec48820_5413_1_370 Bool.false (nat_lit 3979) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48820_5413_1_518 e) ec48820_5413_1_232 (ec48820_5413_1_61 e) ec48820_5413_1_236 ec48820_5413_1_223 (ec48820_5413_1_516 e ec48820_5413_1_82 ec48820_5413_1_232 (ec48820_5413_1_449 e) (ec48820_5413_1_585 e)) (ec48820_5413_1_610 e) (ec48820_5413_1_386 e ec_h0))) (ec48820_5413_1_523 e ec48820_5413_1_233 ec48820_5413_1_353 Bool.true Bool.true (ec48820_5413_1_522 e ec48820_5413_1_204 Bool.true (nat_lit 398068) (ec48820_5413_1_519 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_41 (nat_lit 0) ec48820_5413_1_187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48820_5413_1_518 e)) (ec48820_5413_1_517 e ec48820_5413_1_0 ec48820_5413_1_41 (ec48820_5413_1_297 e) (ec48820_5413_1_616 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec48820_5413_1_519 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec48820_5413_1_41) ec48820_5413_1_242 ec48820_5413_1_199 ec48820_5413_1_219 (ec48820_5413_1_532 e (nat_lit 69) (ec48820_5413_1_618 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48820_5413_1_518 e) ec48820_5413_1_229 ec48820_5413_1_201 (nat_lit 100) (ec48820_5413_1_517 e ec48820_5413_1_38 ec48820_5413_1_229 (ec48820_5413_1_350 e) (ec48820_5413_1_611 e))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))) (ec48820_5413_1_523 e ec48820_5413_1_388 ec48820_5413_1_453 Bool.false Bool.false (ec48820_5413_1_522 e ec48820_5413_1_379 Bool.false (nat_lit 3979) (ec48820_5413_1_521 e ec48820_5413_1_210 ec48820_5413_1_232 ec48820_5413_1_273 ec48820_5413_1_244 (ec48820_5413_1_516 e ec48820_5413_1_111 ec48820_5413_1_210 (ec48820_5413_1_502 e) (ec48820_5413_1_514 e)) (ec48820_5413_1_517 e ec48820_5413_1_82 ec48820_5413_1_232 (ec48820_5413_1_449 e) (ec48820_5413_1_585 e)) ec48820_5413_1_217)) (ec48820_5413_1_523 e ec48820_5413_1_375 ec48820_5413_1_356 Bool.false Bool.false (ec48820_5413_1_522 e ec48820_5413_1_367 Bool.false (nat_lit 3979) (ec48820_5413_1_521 e ec48820_5413_1_67 ec48820_5413_1_210 ec48820_5413_1_202 ec48820_5413_1_263 (ec48820_5413_1_532 e (nat_lit 100) (ec48820_5413_1_618 e)) (ec48820_5413_1_517 e ec48820_5413_1_111 ec48820_5413_1_210 (ec48820_5413_1_502 e) (ec48820_5413_1_514 e)) ec48820_5413_1_307)) (ec48820_5413_1_522 e ec48820_5413_1_345 Bool.false (nat_lit 19) (ec48820_5413_1_521 e (ec48820_5413_1_94 e) (ec48820_5413_1_272 e) ec48820_5413_1_251 ec48820_5413_1_149 (ec48820_5413_1_520 e (ec48820_5413_1_61 e) ec48820_5413_1_224 (nat_lit 200) (ec48820_5413_1_516 e ec48820_5413_1_52 (ec48820_5413_1_61 e) (ec48820_5413_1_432 e) (ec48820_5413_1_609 e))) (ec48820_5413_1_517 e (nat_lit 1) (ec48820_5413_1_272 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1640596)) (ec48820_5413_1_617 e)) (ec48820_5413_1_189 e)))))

private theorem ec48820_5413_1_686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) ec48820_5413_1_510 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_437 ec48820_5413_1_510) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_569 e ec48820_5413_1_437 ec48820_5413_1_510 Bool.true Bool.false (ec48820_5413_1_684 e ec_h0)

private theorem ec48820_5413_1_687 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec48820_5413_1_242 ec48820_5413_1_70 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_336 ec48820_5413_1_296) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_598 e ec48820_5413_1_242 ec48820_5413_1_70 ec48820_5413_1_336 ec48820_5413_1_296 (ec48820_5413_1_597 e ec48820_5413_1_229 ec48820_5413_1_333 (nat_lit 100) (ec48820_5413_1_590 e ec48820_5413_1_120 ec48820_5413_1_229 (ec48820_5413_1_540 e) (ec48820_5413_1_641 e))) (ec48820_5413_1_595 e ec48820_5413_1_41 ec48820_5413_1_280 (nat_lit 70) (ec48820_5413_1_647 e))

private theorem ec48820_5413_1_688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_336 ec48820_5413_1_296) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_687 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec48820_5413_1_689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec48820_5413_1_332 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_274 e) (ec48820_5413_1_34 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_442 ec48820_5413_1_318) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_660 e (ec48820_5413_1_594 e ec48820_5413_1_76 (ec48820_5413_1_332 e) (ec48820_5413_1_534 e) (ec48820_5413_1_642 e))

private theorem ec48820_5413_1_690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_442 ec48820_5413_1_318) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_689 e ((ec48820_5413_1_302 e).2.2.2.2.2.2.1 (ec48820_5413_1_504 e ec_h0))

private theorem ec48820_5413_1_691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_441 ec48820_5413_1_394) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_671 e (ec48820_5413_1_575 e (ec48820_5413_1_168 e) (ec48820_5413_1_491 e) ec48820_5413_1_287 ec48820_5413_1_267 (ec48820_5413_1_573 e ec48820_5413_1_101 (ec48820_5413_1_168 e) (ec48820_5413_1_527 e) (ec48820_5413_1_620 e)) (ec48820_5413_1_629 e) (ec48820_5413_1_479 e).1)

private theorem ec48820_5413_1_692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) ec48820_5413_1_314 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_429 ec48820_5413_1_314) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_599 e ec48820_5413_1_429 ec48820_5413_1_314 Bool.true Bool.true (ec48820_5413_1_688 e)

private theorem ec48820_5413_1_693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_226 ec48820_5413_1_227) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_648 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe ec48820_5413_1_214 ec48820_5413_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec48820_5413_1_214 ec48820_5413_1_69) ec48820_5413_1_232 ec48820_5413_1_316 (ec48820_5413_1_42 ec48820_5413_1_214 ec48820_5413_1_41 ec48820_5413_1_216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444 (Nat.add ec48820_5413_1_393 ec48820_5413_1_382) ec48820_5413_1_316 ec48820_5413_1_232 (Nat.add ec48820_5413_1_125 ec48820_5413_1_185) (ec48820_5413_1_95 ec48820_5413_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP ec48820_5413_1_455 ec48820_5413_1_66 ec48820_5413_1_237 ec48820_5413_1_125 ec48820_5413_1_185 (ec48820_5413_1_457 ec48820_5413_1_8 ec48820_5413_1_66 ec48820_5413_1_119 ec48820_5413_1_580) (ec48820_5413_1_466 ec48820_5413_1_229 ec48820_5413_1_161 (nat_lit 64) (ec48820_5413_1_457 ec48820_5413_1_35 ec48820_5413_1_229 ec48820_5413_1_257 ec48820_5413_1_545))) (ec48820_5413_1_459 ec48820_5413_1_51 ec48820_5413_1_232 ec48820_5413_1_384 ec48820_5413_1_456) (nat_lit 9) ((by decide +kernel)) (ec48820_5413_1_460 ec48820_5413_1_393 ec48820_5413_1_382 Bool.true Bool.true (ec48820_5413_1_460 ec48820_5413_1_196 ec48820_5413_1_326 Bool.false Bool.true (ec48820_5413_1_464 ec48820_5413_1_157 Bool.false (nat_lit 9) (ec48820_5413_1_461 ec48820_5413_1_66 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_140 (nat_lit 0) (ec48820_5413_1_459 ec48820_5413_1_8 ec48820_5413_1_66 ec48820_5413_1_119 ec48820_5413_1_580) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec48820_5413_1_455) ec48820_5413_1_121)) (ec48820_5413_1_464 ec48820_5413_1_310 Bool.true (nat_lit 63) (ec48820_5413_1_462 ec48820_5413_1_239 ec48820_5413_1_63 ec48820_5413_1_186 ec48820_5413_1_123 (ec48820_5413_1_463 ec48820_5413_1_229 ec48820_5413_1_159 (nat_lit 10) (ec48820_5413_1_459 ec48820_5413_1_35 ec48820_5413_1_229 ec48820_5413_1_257 ec48820_5413_1_545)) (ec48820_5413_1_466 ec48820_5413_1_41 ec48820_5413_1_109 (nat_lit 7) ec48820_5413_1_607) ec48820_5413_1_612))) (ec48820_5413_1_460 ec48820_5413_1_324 ec48820_5413_1_165 Bool.false Bool.true (ec48820_5413_1_464 ec48820_5413_1_309 Bool.false (nat_lit 9) (ec48820_5413_1_461 ec48820_5413_1_67 ec48820_5413_1_232 ec48820_5413_1_136 ec48820_5413_1_175 (ec48820_5413_1_463 ec48820_5413_1_41 ec48820_5413_1_107 (nat_lit 100) (ec48820_5413_1_459 (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640)) ec48820_5413_1_587)) (ec48820_5413_1_457 ec48820_5413_1_51 ec48820_5413_1_232 ec48820_5413_1_384 ec48820_5413_1_456) ec48820_5413_1_525)) (ec48820_5413_1_464 ec48820_5413_1_141 Bool.true (nat_lit 551) (ec48820_5413_1_462 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_41 (nat_lit 0) ec48820_5413_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec48820_5413_1_455) ec48820_5413_1_607 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))

private theorem ec48820_5413_1_694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_246 ec48820_5413_1_340) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_566 e ec48820_5413_1_69 (ec48820_5413_1_245 e) ec48820_5413_1_246 ec48820_5413_1_340 (ec48820_5413_1_567 e ec48820_5413_1_41 ec48820_5413_1_218 (nat_lit 18446744073709551616) (ec48820_5413_1_640 e)) (ec48820_5413_1_613 e) (ec48820_5413_1_673 e ec_h0)

private theorem ec48820_5413_1_695 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.mul (Nat.succ (nat_lit 99)) ec48820_5413_1_496) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_601 e ec48820_5413_1_496 Bool.false (nat_lit 99) (ec48820_5413_1_690 e ec_h0)

private theorem ec48820_5413_1_696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) ec48820_5413_1_493 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_508 ec48820_5413_1_493) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_577 e ec48820_5413_1_508 ec48820_5413_1_493 Bool.false Bool.true (ec48820_5413_1_691 e)

private theorem ec48820_5413_1_697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec48820_5413_1_69 (ec48820_5413_1_243 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_289 ec48820_5413_1_292) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_657 e (ec48820_5413_1_594 e ec48820_5413_1_28 (ec48820_5413_1_243 e) (ec48820_5413_1_355 e) (ec48820_5413_1_644 e))

private theorem ec48820_5413_1_698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec48820_5413_1_276 e) (ec48820_5413_1_243 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_295 ec48820_5413_1_271) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_600 e (ec48820_5413_1_243 e) (ec48820_5413_1_276 e) ec48820_5413_1_295 ec48820_5413_1_271 (ec48820_5413_1_590 e ec48820_5413_1_28 (ec48820_5413_1_243 e) (ec48820_5413_1_355 e) (ec48820_5413_1_644 e)) (ec48820_5413_1_594 e (nat_lit 1) (ec48820_5413_1_276 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14757395258967641298400)) (ec48820_5413_1_646 e))

private theorem ec48820_5413_1_699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_295 ec48820_5413_1_271) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_698 e (ec48820_5413_1_254 e).2

private theorem ec48820_5413_1_700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.mul (Nat.succ (nat_lit 9)) ec48820_5413_1_359) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_576 e ec48820_5413_1_359 Bool.true (nat_lit 9) (ec48820_5413_1_693 e)

private theorem ec48820_5413_1_701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.mul (Nat.succ (nat_lit 35)) ec48820_5413_1_408) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_568 e ec48820_5413_1_408 Bool.true (nat_lit 35) (ec48820_5413_1_694 e ec_h0)

private theorem ec48820_5413_1_702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) ec48820_5413_1_430 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_500 ec48820_5413_1_430) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_599 e ec48820_5413_1_500 ec48820_5413_1_430 Bool.false Bool.true (ec48820_5413_1_695 e ec_h0)

private theorem ec48820_5413_1_703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_391 ec48820_5413_1_465) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_569 e ec48820_5413_1_391 ec48820_5413_1_465 Bool.false Bool.false (ec48820_5413_1_563 e (ec48820_5413_1_98 e) (ec48820_5413_1_45 e) ec48820_5413_1_293 ec48820_5413_1_235 (ec48820_5413_1_559 e ec48820_5413_1_90 (ec48820_5413_1_98 e) (ec48820_5413_1_399 e) (ec48820_5413_1_627 e)) (ec48820_5413_1_637 e) (OAI.NumberTheory.Transcendence.Mobile.Layout.log_cardB e)) (ec48820_5413_1_654 e)

private theorem ec48820_5413_1_704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) ec48820_5413_1_400 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_373 ec48820_5413_1_400) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_577 e ec48820_5413_1_373 ec48820_5413_1_400 Bool.true Bool.false (ec48820_5413_1_700 e)

private theorem ec48820_5413_1_705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.mul (Nat.succ (nat_lit 199)) ec48820_5413_1_395) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_601 e ec48820_5413_1_395 Bool.false (nat_lit 199) (ec48820_5413_1_699 e)

private theorem ec48820_5413_1_706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) ec48820_5413_1_503 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_412 ec48820_5413_1_503) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_569 e ec48820_5413_1_412 ec48820_5413_1_503 Bool.true Bool.true (ec48820_5413_1_701 e ec_h0)

private theorem ec48820_5413_1_707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) ec48820_5413_1_513 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_402 ec48820_5413_1_513) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_599 e ec48820_5413_1_402 ec48820_5413_1_513 Bool.false Bool.false (ec48820_5413_1_705 e)

private theorem ec48820_5413_1_708 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec48820_5413_1_499 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_492 e) ec48820_5413_1_247) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_308 ec48820_5413_1_439) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_598 e (ec48820_5413_1_499 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_492 e) ec48820_5413_1_247) ec48820_5413_1_308 ec48820_5413_1_439 (ec48820_5413_1_590 e ec48820_5413_1_59 (ec48820_5413_1_499 e) (ec48820_5413_1_435 e) (ec48820_5413_1_643 e)) (ec48820_5413_1_674 e)

private theorem ec48820_5413_1_709 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec48820_5413_1_61 e) (ec48820_5413_1_381 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e) (Nat.add ec48820_5413_1_498 ec48820_5413_1_509) (ec48820_5413_1_61 e) (ec48820_5413_1_381 e) ec48820_5413_1_223 (Nat.add ec48820_5413_1_163 ec48820_5413_1_221) (ec48820_5413_1_610 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48820_5413_1_518 e) (ec48820_5413_1_272 e) ec48820_5413_1_234 ec48820_5413_1_163 ec48820_5413_1_221 (ec48820_5413_1_516 e (nat_lit 1) (ec48820_5413_1_272 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1640596)) (ec48820_5413_1_617 e)) (ec48820_5413_1_520 e ec48820_5413_1_229 ec48820_5413_1_208 (nat_lit 5) (ec48820_5413_1_516 e ec48820_5413_1_38 ec48820_5413_1_229 (ec48820_5413_1_350 e) (ec48820_5413_1_611 e)))) (nat_lit 19) ((by decide +kernel)) (ec48820_5413_1_685 e ec_h0)

private theorem ec48820_5413_1_710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48820_5413_1_269 e) (ec48820_5413_1_45 e) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48820_5413_1_269 e) (ec48820_5413_1_45 e)) (ec48820_5413_1_381 e) (ec48820_5413_1_61 e) (ec48820_5413_1_22 (nat_lit 5) (nat_lit 0) (ec48820_5413_1_245 e) (ec48820_5413_1_45 e) (ec48820_5413_1_431 e ec_h0)) (ec48820_5413_1_709 e ec_h0)

private theorem ec48820_5413_1_711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec48820_5413_1_45 e) (ec48820_5413_1_269 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec48820_5413_1_269 e) (ec48820_5413_1_45 e) (ec48820_5413_1_710 e ec_h0)

private theorem ec48820_5413_1_712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_451 ec48820_5413_1_434) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_665 e (ec48820_5413_1_678 e ec_h0)

private theorem ec48820_5413_1_713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_373 ec48820_5413_1_400) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_704 e (ec48820_5413_1_575 e (ec48820_5413_1_13 e) (ec48820_5413_1_168 e) ec48820_5413_1_283 ec48820_5413_1_291 (ec48820_5413_1_573 e ec48820_5413_1_89 (ec48820_5413_1_13 e) (ec48820_5413_1_512 e) (ec48820_5413_1_622 e)) (ec48820_5413_1_570 e ec48820_5413_1_101 (ec48820_5413_1_168 e) (ec48820_5413_1_527 e) (ec48820_5413_1_620 e)) (ec48820_5413_1_606 e ec_h0))

private theorem ec48820_5413_1_714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_248 ec48820_5413_1_346) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_566 e (ec48820_5413_1_45 e) (ec48820_5413_1_269 e) ec48820_5413_1_248 ec48820_5413_1_346 (ec48820_5413_1_559 e ec48820_5413_1_9 (ec48820_5413_1_45 e) ec48820_5413_1_100 (ec48820_5413_1_634 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48820_5413_1_560 e) (ec48820_5413_1_245 e) ec48820_5413_1_340 (nat_lit 32) (ec48820_5413_1_613 e)) (ec48820_5413_1_711 e ec_h0)

private theorem ec48820_5413_1_715 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_429 ec48820_5413_1_314) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_692 e (ec48820_5413_1_664 e)

private theorem ec48820_5413_1_716 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_436 ec48820_5413_1_501) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_683 e ec_h0 (ec48820_5413_1_675 e ec_h0)

private theorem ec48820_5413_1_717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.mul (Nat.succ (nat_lit 1)) ec48820_5413_1_411) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_568 e ec48820_5413_1_411 Bool.true (nat_lit 1) (ec48820_5413_1_714 e ec_h0)

private theorem ec48820_5413_1_718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) ec48820_5413_1_537 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_490 ec48820_5413_1_537) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_599 e ec48820_5413_1_490 ec48820_5413_1_537 Bool.true Bool.false (ec48820_5413_1_715 e)

private theorem ec48820_5413_1_719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) ec48820_5413_1_539 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_533 ec48820_5413_1_539) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_577 e ec48820_5413_1_533 ec48820_5413_1_539 Bool.true Bool.true (ec48820_5413_1_716 e ec_h0)

private theorem ec48820_5413_1_720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_289 ec48820_5413_1_292) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_697 e (ec48820_5413_1_670 e ec_h0)

private theorem ec48820_5413_1_721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.mul (Nat.succ (nat_lit 199)) ec48820_5413_1_405) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_601 e ec48820_5413_1_405 Bool.true (nat_lit 199) (ec48820_5413_1_720 e ec_h0)

private theorem ec48820_5413_1_722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) ec48820_5413_1_535 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_409 ec48820_5413_1_535) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_599 e ec48820_5413_1_409 ec48820_5413_1_535 Bool.true Bool.true (ec48820_5413_1_721 e ec_h0)

private theorem ec48820_5413_1_723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_437 ec48820_5413_1_510) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_686 e ec_h0 (ec48820_5413_1_703 e)

private theorem ec48820_5413_1_724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) ec48820_5413_1_555 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_538 ec48820_5413_1_555) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_569 e ec48820_5413_1_538 ec48820_5413_1_555 Bool.true Bool.true (ec48820_5413_1_723 e ec_h0)

private theorem ec48820_5413_1_725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_390 ec48820_5413_1_427) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_569 e ec48820_5413_1_390 ec48820_5413_1_427 Bool.false Bool.true (ec48820_5413_1_563 e (ec48820_5413_1_13 e) (ec48820_5413_1_168 e) ec48820_5413_1_268 ec48820_5413_1_279 (ec48820_5413_1_559 e ec48820_5413_1_36 (ec48820_5413_1_13 e) (ec48820_5413_1_230 e) (ec48820_5413_1_632 e)) (ec48820_5413_1_562 e ec48820_5413_1_57 (ec48820_5413_1_168 e) (ec48820_5413_1_315 e) (ec48820_5413_1_628 e)) (ec48820_5413_1_606 e ec_h0)) (ec48820_5413_1_717 e ec_h0)

private theorem ec48820_5413_1_726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_508 ec48820_5413_1_493) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_696 e (ec48820_5413_1_713 e ec_h0)

private theorem ec48820_5413_1_727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_402 ec48820_5413_1_513) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_707 e (ec48820_5413_1_712 e ec_h0)

private theorem ec48820_5413_1_728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_412 ec48820_5413_1_503) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_706 e ec_h0 (ec48820_5413_1_725 e ec_h0)

private theorem ec48820_5413_1_729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_524 ec48820_5413_1_530) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_680 e (ec48820_5413_1_728 e ec_h0)

private theorem ec48820_5413_1_730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_533 ec48820_5413_1_539) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_719 e ec_h0 (ec48820_5413_1_726 e ec_h0)

private theorem ec48820_5413_1_731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_490 ec48820_5413_1_537) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_718 e (ec48820_5413_1_727 e ec_h0)

private theorem ec48820_5413_1_732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) ec48820_5413_1_605 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_552 ec48820_5413_1_605) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_599 e ec48820_5413_1_552 ec48820_5413_1_605 Bool.true Bool.true (ec48820_5413_1_731 e ec_h0)

private theorem ec48820_5413_1_733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec48820_5413_1_497 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48820_5413_1_491 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) (Nat.add ec48820_5413_1_533 ec48820_5413_1_539) (ec48820_5413_1_497 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48820_5413_1_491 e)) (ec48820_5413_1_192 ec48820_5413_1_150) (Nat.mul (nat_lit 2) ec48820_5413_1_261) (ec48820_5413_1_570 e ec48820_5413_1_150 (ec48820_5413_1_497 e) (ec48820_5413_1_541 e) (ec48820_5413_1_574 e)) (ec48820_5413_1_579 e (ec48820_5413_1_491 e) ec48820_5413_1_261 (nat_lit 2) (ec48820_5413_1_573 e ec48820_5413_1_55 (ec48820_5413_1_491 e) (ec48820_5413_1_380 e) (ec48820_5413_1_626 e))) (nat_lit 0) ((by decide +kernel)) (ec48820_5413_1_730 e ec_h0)

private theorem ec48820_5413_1_734 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_538 ec48820_5413_1_555) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_724 e ec_h0 (ec48820_5413_1_729 e ec_h0)

private theorem ec48820_5413_1_735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec48820_5413_1_443 e) (ec48820_5413_1_168 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) (Nat.add ec48820_5413_1_538 ec48820_5413_1_555) (ec48820_5413_1_443 e) (ec48820_5413_1_168 e) (ec48820_5413_1_211 ec48820_5413_1_114) (ec48820_5413_1_215 ec48820_5413_1_57) (ec48820_5413_1_562 e ec48820_5413_1_114 (ec48820_5413_1_443 e) (ec48820_5413_1_440 e) (ec48820_5413_1_623 e)) (ec48820_5413_1_559 e ec48820_5413_1_57 (ec48820_5413_1_168 e) (ec48820_5413_1_315 e) (ec48820_5413_1_628 e)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec48820_5413_1_734 e ec_h0)

private theorem ec48820_5413_1_736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (@Max.max Real Real.instMax (ec48820_5413_1_168 e) (ec48820_5413_1_443 e)) (ec48820_5413_1_168 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec48820_5413_1_479 e).2.2.2 (ec48820_5413_1_735 e ec_h0)

private theorem ec48820_5413_1_737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_491 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_168 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec48820_5413_1_491 e) (ec48820_5413_1_168 e) (ec48820_5413_1_736 e ec_h0)

private theorem ec48820_5413_1_738 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_347 ec48820_5413_1_366) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_602 e (ec48820_5413_1_492 e) (ec48820_5413_1_195 e) ec48820_5413_1_347 ec48820_5413_1_366 (ec48820_5413_1_590 e ec48820_5413_1_155 (ec48820_5413_1_492 e) (ec48820_5413_1_551 e) (ec48820_5413_1_631 e)) (ec48820_5413_1_594 e ec48820_5413_1_220 (ec48820_5413_1_195 e) (ec48820_5413_1_586 e) (ec48820_5413_1_591 e)) (ec48820_5413_1_737 e ec_h0)

private theorem ec48820_5413_1_739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.mul (Nat.succ (nat_lit 99)) ec48820_5413_1_447) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_601 e ec48820_5413_1_447 Bool.false (nat_lit 99) (ec48820_5413_1_738 e ec_h0)

private theorem ec48820_5413_1_740 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec48820_5413_1_497 e) (ec48820_5413_1_321 e)) → @LT.lt Real Real.instLT (ec48820_5413_1_321 e) (ec48820_5413_1_497 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec48820_5413_1_497 e) (ec48820_5413_1_321 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec48820_5413_1_497 e) (ec48820_5413_1_321 e) h

private theorem ec48820_5413_1_741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec48820_5413_1_497 e) (ec48820_5413_1_321 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec48820_5413_1_497 e) (ec48820_5413_1_321 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) (Nat.add ec48820_5413_1_552 ec48820_5413_1_605) (ec48820_5413_1_732 e ec_h0 (ec48820_5413_1_599 e ec48820_5413_1_553 ec48820_5413_1_544 Bool.true Bool.true (ec48820_5413_1_666 e ec_h0 (ec48820_5413_1_702 e ec_h0 (ec48820_5413_1_601 e ec48820_5413_1_425 Bool.true (nat_lit 99) (ec48820_5413_1_682 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec48820_5413_1_321 e) (ec48820_5413_1_497 e) (ec48820_5413_1_740 e h) (ec48820_5413_1_504 e ec_h0)))))) (ec48820_5413_1_722 e ec_h0 (ec48820_5413_1_599 e ec48820_5413_1_495 ec48820_5413_1_452 Bool.true Bool.false (ec48820_5413_1_601 e ec48820_5413_1_494 Bool.true (nat_lit 99) (ec48820_5413_1_708 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec48820_5413_1_497 e) (ec48820_5413_1_491 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48820_5413_1_321 e) (ec48820_5413_1_497 e) ((ec48820_5413_1_302 e).1 ((ec48820_5413_1_170 e).1 (ec48820_5413_1_26 e).1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48820_5413_1_13 e) (ec48820_5413_1_167 e ec_h0))) (ec48820_5413_1_740 e h)) (ec48820_5413_1_733 e ec_h0)))) (ec48820_5413_1_739 e ec_h0))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma nudge_bound_oai (hw : w.Valid) {v : e.Tray} (hv : ∀ i, VecSmall (e.k * e.ℓ) (v.η i))
    {d} (hd : ∀ i, VecSmall (-100 * e.frameBound) (frac e.n (d i))) (i) :
    VecSmall e.cap ((v.nudge (w.P false) d).η i) := by
  refine ((hv i).sub ((hd i).gsmul (hw.P_bound false))).mono ?_
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec48820_5413_1_497 e) (ec48820_5413_1_321 e)) (ec48820_5413_1_741 e ec_h0)))

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.nudge_bound_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.nudge_bound_oai
