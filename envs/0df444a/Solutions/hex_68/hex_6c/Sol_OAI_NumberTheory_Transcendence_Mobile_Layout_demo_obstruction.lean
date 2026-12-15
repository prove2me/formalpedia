-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.demo_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:47:13.751707+00:00
-- url     : https://prove2.me/submissions/0d91fdec-bece-4840-8a28-f4777160f84f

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
import Definitions.hex_b1.hex_9e.Def_OAIQ840LP010
import Definitions.hex_d5.hex_7e.Def_OAIQ840LP012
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
import Theorems.hex_c8.hex_89.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_42.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules
import Theorems.hex_10.hex_80.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule
import Theorems.hex_21.hex_b4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules
import Theorems.hex_73.hex_f9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_36.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_mul
import Theorems.hex_f9.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_43.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven
import Theorems.hex_83.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_28.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_7a.hex_4c.Thm_OAI_NumberTheory_Transcendence_Compiler_Samples_Resolves_mono
import Theorems.hex_17.hex_aa.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_CloseDown_obstruction
import Theorems.hex_ce.hex_52.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_Lattice_bound
import Theorems.hex_09.hex_23.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_Lattice_solves
import Theorems.hex_25.hex_c9.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_M_quota
import Theorems.hex_e8.hex_07.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_Y_quota
import Theorems.hex_d1.hex_c7.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_bScale
import Theorems.hex_f7.hex_f0.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_degree_lt_edge
import Theorems.hex_a7.hex_19.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec12990_1786_1_1937
import Theorems.hex_bc.hex_12.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_edge_le_deg
import Theorems.hex_25.hex_0f.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale
import Theorems.hex_a9.hex_1c.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_quota_pos
import Theorems.hex_1d.hex_f7.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_sectors_quota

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
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Good
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The good execution

At a good specialization the gate implements (possibly after changes
of basis, rank and small errors, and using a subset of the samples) a
well-conditioned demonstration, so is not down.

In the amplified variant the sample grid need not be well-conditioned
enough relative to the *ideal execution* precision. Instead we go
through the *localized* machine at much higher precision to clean the
labels and change the grid. Only then do we use the ideal execution,
at the new samples.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable {e : Layout} [Big e] {w : e.WorldData} {G : Strategy e.setup}

section Demo

private theorem ec12990_1245_1_1 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale e ec_h0

private theorem ec12990_1245_1_6 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1245_1_1 e ec_h0).2

private theorem ec12990_1245_1_7 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1245_1_6 e ec_h0).1

private theorem ec12990_1245_1_20 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec12990_1245_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_13 e)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_13 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec12990_1245_1_13 e))) (And (@LT.lt Real Real.instLT (ec12990_1245_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec12990_1245_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec12990_1245_1_13 e))) (@LE.le Real Real.instLE (ec12990_1245_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec12990_1245_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec12990_1245_1_13 e)

private theorem ec12990_1245_1_29 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_13 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1245_1_13 e) ec12990_1245_1_10)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1245_1_13 e) ec12990_1245_1_10)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_1245_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_13 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_13 e) → @LE.le Real Real.instLE (ec12990_1245_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1245_1_13 e) ec12990_1245_1_10) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec12990_1245_1_13 e) ec12990_1245_1_10 ((by decide +kernel))).2

private theorem ec12990_1245_1_33 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec12990_1245_1_32)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec12990_1245_1_32)) ec12990_1245_1_32) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec12990_1245_1_32

private theorem ec12990_1245_1_40 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_1245_1_39 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec12990_1245_1_39 e))) (ec12990_1245_1_39 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec12990_1245_1_39 e)

private theorem ec12990_1245_1_42 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_1245_1_39 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_1245_1_40 e).1

private theorem ec12990_1245_1_48 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_38 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_4 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_38 e) → @LT.lt Real Real.instLT (ec12990_1245_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1245_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_4 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1245_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_1245_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_38 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_4 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_38 e) → @LE.le Real Real.instLE (ec12990_1245_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1245_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_4 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1245_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_1245_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_38 e) → @LE.le Real Real.instLE (ec12990_1245_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_4 e) → @LE.le Real Real.instLE (ec12990_1245_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_38 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_4 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_38 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_4 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec12990_1245_1_38 e) (ec12990_1245_1_4 e)

private theorem ec12990_1245_1_74 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_59 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_21 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_59 e) → @LT.lt Real Real.instLT (ec12990_1245_1_21 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1245_1_59 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_21 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1245_1_59 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_1245_1_21 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_59 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_21 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_59 e) → @LE.le Real Real.instLE (ec12990_1245_1_21 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1245_1_59 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_21 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1245_1_59 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_1245_1_21 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_59 e) → @LE.le Real Real.instLE (ec12990_1245_1_59 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1245_1_21 e) → @LE.le Real Real.instLE (ec12990_1245_1_21 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_59 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_21 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_59 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1245_1_21 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec12990_1245_1_59 e) (ec12990_1245_1_21 e)

private theorem ec12990_1245_1_91 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1245_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1245_1_41 e) (ec12990_1245_1_13 e) (ec12990_1245_1_42 e) (ec12990_1245_1_7 e ec_h0)

private theorem ec12990_1245_1_115 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_38 e) (ec12990_1245_1_4 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1245_1_48 e).1 ((ec12990_1245_1_29 e).1 (ec12990_1245_1_91 e ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1245_1_14 (ec12990_1245_1_4 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec12990_1245_1_6 e ec_h0).2)

private theorem ec12990_1245_1_124 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1245_1_59 e) (ec12990_1245_1_21 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1245_1_74 e).1 (ec12990_1245_1_115 e ec_h0) ((ec12990_1245_1_20 e).2.1 (ec12990_1245_1_91 e ec_h0))

private theorem ec12990_1245_1_138 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 243009847428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 243009847428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1245_1_47 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e)

private theorem ec12990_1245_1_139 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 243009847428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 243009847428) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e)

private theorem ec12990_1245_1_140 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 243009847428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 243009847428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 243009847428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1245_1_47 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e)

private theorem ec12990_1245_1_141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_47 (ec12990_1245_1_135 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e)

private theorem ec12990_1245_1_142 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_1245_1_137 e)

private theorem ec12990_1245_1_143 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_1245_1_137 e)

private theorem ec12990_1245_1_144 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_1245_1_137 e)

private theorem ec12990_1245_1_145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_1245_1_137 e)

private theorem ec12990_1245_1_146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec12990_1245_1_137 e)

private theorem ec12990_1245_1_147 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_1245_1_137 e)

private theorem ec12990_1245_1_148 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_1245_1_137 e)

private theorem ec12990_1245_1_150 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e)) (ec12990_1245_1_18 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1245_1_47 ec12990_1245_1_44) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_138 e ec12990_1245_1_44 (ec12990_1245_1_18 e) (ec12990_1245_1_133 e) (ec12990_1245_1_141 e)

private theorem ec12990_1245_1_151 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_44 (ec12990_1245_1_133 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_44 (ec12990_1245_1_18 e) (ec12990_1245_1_133 e) (ec12990_1245_1_141 e)

private theorem ec12990_1245_1_152 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_37 (ec12990_1245_1_132 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_37 (ec12990_1245_1_9 e) (ec12990_1245_1_132 e) (ec12990_1245_1_151 e)

private theorem ec12990_1245_1_153 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_35 (ec12990_1245_1_131 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_35 (ec12990_1245_1_43 e) (ec12990_1245_1_131 e) (ec12990_1245_1_152 e)

private theorem ec12990_1245_1_154 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_31 (ec12990_1245_1_130 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_31 (ec12990_1245_1_19 e) (ec12990_1245_1_130 e) (ec12990_1245_1_153 e)

private theorem ec12990_1245_1_155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_30 (ec12990_1245_1_128 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_30 (ec12990_1245_1_45 e) (ec12990_1245_1_128 e) (ec12990_1245_1_154 e)

private theorem ec12990_1245_1_156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_28 (ec12990_1245_1_126 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_28 (ec12990_1245_1_23 e) (ec12990_1245_1_126 e) (ec12990_1245_1_155 e)

private theorem ec12990_1245_1_157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_27 (ec12990_1245_1_122 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_27 (ec12990_1245_1_63 e) (ec12990_1245_1_122 e) (ec12990_1245_1_156 e)

private theorem ec12990_1245_1_158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_25 (ec12990_1245_1_117 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_25 (ec12990_1245_1_85 e) (ec12990_1245_1_117 e) (ec12990_1245_1_157 e)

private theorem ec12990_1245_1_159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_22 (ec12990_1245_1_109 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_22 (ec12990_1245_1_39 e) (ec12990_1245_1_109 e) (ec12990_1245_1_158 e)

private theorem ec12990_1245_1_160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_15 ec12990_1245_1_92 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_15 (ec12990_1245_1_46 e) ec12990_1245_1_92 (ec12990_1245_1_159 e)

private theorem ec12990_1245_1_161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_11 ec12990_1245_1_67 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_11 ec12990_1245_1_32 ec12990_1245_1_67 (ec12990_1245_1_160 e)

private theorem ec12990_1245_1_162 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) ec12990_1245_1_3 ec12990_1245_1_24 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_139 e ec12990_1245_1_3 ec12990_1245_1_36 ec12990_1245_1_24 (ec12990_1245_1_161 e)

private theorem ec12990_1245_1_163 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e)) ec12990_1245_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1245_1_47 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_138 e (nat_lit 1) ec12990_1245_1_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 243009847428)) (ec12990_1245_1_162 e)

private theorem ec12990_1245_1_164 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_1245_1_85 e) (ec12990_1245_1_9 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_68 ec12990_1245_1_87) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_143 e (ec12990_1245_1_85 e) (ec12990_1245_1_9 e) ec12990_1245_1_68 ec12990_1245_1_87 (ec12990_1245_1_140 e ec12990_1245_1_25 (ec12990_1245_1_85 e) (ec12990_1245_1_117 e) (ec12990_1245_1_157 e)) (ec12990_1245_1_138 e ec12990_1245_1_37 (ec12990_1245_1_9 e) (ec12990_1245_1_132 e) (ec12990_1245_1_151 e))

private theorem ec12990_1245_1_165 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1245_1_45 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_1245_1_19 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_81 ec12990_1245_1_75) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_145 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_1245_1_19 e)) (ec12990_1245_1_45 e) ec12990_1245_1_81 ec12990_1245_1_75 (ec12990_1245_1_147 e (ec12990_1245_1_19 e) ec12990_1245_1_77 (nat_lit 1000) (ec12990_1245_1_140 e ec12990_1245_1_31 (ec12990_1245_1_19 e) (ec12990_1245_1_130 e) (ec12990_1245_1_153 e))) (ec12990_1245_1_138 e ec12990_1245_1_30 (ec12990_1245_1_45 e) (ec12990_1245_1_128 e) (ec12990_1245_1_154 e))

private theorem ec12990_1245_1_166 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_81 ec12990_1245_1_75) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_165 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec12990_1245_1_12 e) ec12990_1245_1_8 ((by decide +kernel))).2.2.1

private theorem ec12990_1245_1_167 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1245_1_46 e) (ec12990_1245_1_18 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_62 ec12990_1245_1_88) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_148 e (ec12990_1245_1_46 e) (ec12990_1245_1_18 e) ec12990_1245_1_62 ec12990_1245_1_88 (ec12990_1245_1_140 e ec12990_1245_1_15 (ec12990_1245_1_46 e) ec12990_1245_1_92 (ec12990_1245_1_159 e)) (ec12990_1245_1_150 e)

private theorem ec12990_1245_1_168 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1245_1_14)) (Nat.mul (nat_lit 100) ec12990_1245_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_147 e ec12990_1245_1_14 ec12990_1245_1_52 (nat_lit 100) (ec12990_1245_1_140 e (nat_lit 1) ec12990_1245_1_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 243009847428)) (ec12990_1245_1_162 e))

private theorem ec12990_1245_1_169 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_1245_1_14) (Nat.mul (nat_lit 1048576) ec12990_1245_1_51) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_1245_1_137 e) ec12990_1245_1_14 ec12990_1245_1_51 (nat_lit 1048576) (ec12990_1245_1_163 e)

private theorem ec12990_1245_1_170 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_62 ec12990_1245_1_88) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_167 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec12990_1245_1_41 e) (ec12990_1245_1_13 e) (ec12990_1245_1_7 e ec_h0) (ec12990_1245_1_42 e))

private theorem ec12990_1245_1_171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.mul (Nat.succ (nat_lit 589823)) ec12990_1245_1_106) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_142 e ec12990_1245_1_106 Bool.false (nat_lit 589823) (ec12990_1245_1_166 e)

private theorem ec12990_1245_1_172 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1245_1_14 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add (nat_lit 0) ec12990_1245_1_51) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_143 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1245_1_14 (nat_lit 0) ec12990_1245_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_1245_1_137 e)) (ec12990_1245_1_163 e)

private theorem ec12990_1245_1_173 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add (nat_lit 0) ec12990_1245_1_51) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_172 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec12990_1245_1_174 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) ec12990_1245_1_32 ec12990_1245_1_58 → @Eq Real ec12990_1245_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1245_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_55 ec12990_1245_1_58) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_145 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1245_1_14) ec12990_1245_1_32 ec12990_1245_1_55 ec12990_1245_1_58 (ec12990_1245_1_168 e)

private theorem ec12990_1245_1_175 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.mul (Nat.succ (nat_lit 8)) ec12990_1245_1_103) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_142 e ec12990_1245_1_103 Bool.false (nat_lit 8) (ec12990_1245_1_170 e ec_h0)

private theorem ec12990_1245_1_176 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.mul (Nat.succ (nat_lit 58972962815)) ec12990_1245_1_57) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_142 e ec12990_1245_1_57 Bool.true (nat_lit 58972962815) (ec12990_1245_1_173 e)

private theorem ec12990_1245_1_177 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) ec12990_1245_1_114 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_105 ec12990_1245_1_114) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_144 e ec12990_1245_1_105 ec12990_1245_1_114 Bool.false Bool.true (ec12990_1245_1_175 e ec_h0)

private theorem ec12990_1245_1_178 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) ec12990_1245_1_96 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_61 ec12990_1245_1_96) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_144 e ec12990_1245_1_61 ec12990_1245_1_96 Bool.true Bool.false (ec12990_1245_1_176 e)

private theorem ec12990_1245_1_179 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1245_1_63 e) (ec12990_1245_1_23 e))) (Nat.add ec12990_1245_1_70 ec12990_1245_1_72) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_146 e (ec12990_1245_1_63 e) (ec12990_1245_1_23 e) ec12990_1245_1_70 ec12990_1245_1_72 (ec12990_1245_1_140 e ec12990_1245_1_27 (ec12990_1245_1_63 e) (ec12990_1245_1_122 e) (ec12990_1245_1_156 e)) (ec12990_1245_1_140 e ec12990_1245_1_28 (ec12990_1245_1_23 e) (ec12990_1245_1_126 e) (ec12990_1245_1_155 e))

private theorem ec12990_1245_1_180 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1245_1_63 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1245_1_43 e) (ec12990_1245_1_9 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_110 ec12990_1245_1_71) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_145 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1245_1_43 e) (ec12990_1245_1_9 e)) (ec12990_1245_1_63 e) ec12990_1245_1_110 ec12990_1245_1_71 (ec12990_1245_1_146 e (ec12990_1245_1_43 e) (ec12990_1245_1_9 e) ec12990_1245_1_83 ec12990_1245_1_86 (ec12990_1245_1_140 e ec12990_1245_1_35 (ec12990_1245_1_43 e) (ec12990_1245_1_131 e) (ec12990_1245_1_152 e)) (ec12990_1245_1_140 e ec12990_1245_1_37 (ec12990_1245_1_9 e) (ec12990_1245_1_132 e) (ec12990_1245_1_151 e))) (ec12990_1245_1_138 e ec12990_1245_1_27 (ec12990_1245_1_63 e) (ec12990_1245_1_122 e) (ec12990_1245_1_156 e))

private theorem ec12990_1245_1_181 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (ec12990_1245_1_85 e) ec12990_1245_1_69 → @Eq Real (ec12990_1245_1_85 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1245_1_63 e) (ec12990_1245_1_23 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_102 ec12990_1245_1_69) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_145 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1245_1_63 e) (ec12990_1245_1_23 e)) (ec12990_1245_1_85 e) ec12990_1245_1_102 ec12990_1245_1_69 (ec12990_1245_1_179 e)

private theorem ec12990_1245_1_182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_110 ec12990_1245_1_71) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_180 e ((ec12990_1245_1_48 e).2.2.2.2.2.2.2.2.2.2.1 (ec12990_1245_1_115 e ec_h0))

private theorem ec12990_1245_1_183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec12990_1245_1_36 (ec12990_1245_1_19 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_53 ec12990_1245_1_78) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_148 e ec12990_1245_1_36 (ec12990_1245_1_19 e) ec12990_1245_1_53 ec12990_1245_1_78 (ec12990_1245_1_140 e ec12990_1245_1_3 ec12990_1245_1_36 ec12990_1245_1_24 (ec12990_1245_1_161 e)) (ec12990_1245_1_138 e ec12990_1245_1_31 (ec12990_1245_1_19 e) (ec12990_1245_1_130 e) (ec12990_1245_1_153 e))

private theorem ec12990_1245_1_184 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_53 ec12990_1245_1_78) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_183 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec12990_1245_1_34 (ec12990_1245_1_12 e) (ec12990_1245_1_1 e ec_h0).1 ec12990_1245_1_33.1)

private theorem ec12990_1245_1_185 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) ec12990_1245_1_116 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_118 ec12990_1245_1_116) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_144 e ec12990_1245_1_118 ec12990_1245_1_116 Bool.false Bool.false (ec12990_1245_1_182 e ec_h0)

private theorem ec12990_1245_1_186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.mul (Nat.succ (nat_lit 589823999)) ec12990_1245_1_100) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_142 e ec12990_1245_1_100 Bool.false (nat_lit 589823999) (ec12990_1245_1_184 e ec_h0)

private theorem ec12990_1245_1_187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1245_1_46 e) (ec12990_1245_1_39 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_66 ec12990_1245_1_64) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_145 e (ec12990_1245_1_39 e) (ec12990_1245_1_46 e) ec12990_1245_1_66 ec12990_1245_1_64 (ec12990_1245_1_140 e ec12990_1245_1_22 (ec12990_1245_1_39 e) (ec12990_1245_1_109 e) (ec12990_1245_1_158 e)) (ec12990_1245_1_138 e ec12990_1245_1_15 (ec12990_1245_1_46 e) ec12990_1245_1_92 (ec12990_1245_1_159 e))

private theorem ec12990_1245_1_188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_66 ec12990_1245_1_64) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_187 e (ec12990_1245_1_40 e).2

private theorem ec12990_1245_1_189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.mul (Nat.succ (nat_lit 8)) ec12990_1245_1_98) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_142 e ec12990_1245_1_98 Bool.false (nat_lit 8) (ec12990_1245_1_188 e)

private theorem ec12990_1245_1_190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) ec12990_1245_1_119 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_99 ec12990_1245_1_119) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_144 e ec12990_1245_1_99 ec12990_1245_1_119 Bool.false Bool.false (ec12990_1245_1_189 e)

private theorem ec12990_1245_1_191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1245_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1245_1_39 e) ec12990_1245_1_17) (Nat.add ec12990_1245_1_65 ec12990_1245_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec12990_1245_1_137 e) (ec12990_1245_1_39 e) ec12990_1245_1_17 ec12990_1245_1_65 ec12990_1245_1_56 (ec12990_1245_1_138 e ec12990_1245_1_22 (ec12990_1245_1_39 e) (ec12990_1245_1_109 e) (ec12990_1245_1_158 e)) (ec12990_1245_1_169 e)

private theorem ec12990_1245_1_192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1245_1_36 ec12990_1245_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_60 ec12990_1245_1_54) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_145 e ec12990_1245_1_32 ec12990_1245_1_36 ec12990_1245_1_60 ec12990_1245_1_54 (ec12990_1245_1_140 e ec12990_1245_1_11 ec12990_1245_1_32 ec12990_1245_1_67 (ec12990_1245_1_160 e)) (ec12990_1245_1_138 e ec12990_1245_1_3 ec12990_1245_1_36 ec12990_1245_1_24 (ec12990_1245_1_161 e))

private theorem ec12990_1245_1_193 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_60 ec12990_1245_1_54) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_192 e ec12990_1245_1_33.2

private theorem ec12990_1245_1_194 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.mul (Nat.succ (nat_lit 589823999)) ec12990_1245_1_94) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_142 e ec12990_1245_1_94 Bool.false (nat_lit 589823999) (ec12990_1245_1_193 e)

private theorem ec12990_1245_1_195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1245_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1245_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_55 ec12990_1245_1_58) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_174 e (ec12990_1245_1_138 e ec12990_1245_1_11 ec12990_1245_1_32 ec12990_1245_1_67 (ec12990_1245_1_160 e))

private theorem ec12990_1245_1_196 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_55 ec12990_1245_1_58) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_195 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec12990_1245_1_32 ec12990_1245_1_14 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))

private theorem ec12990_1245_1_197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.mul (Nat.succ (nat_lit 589823999)) ec12990_1245_1_93) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_142 e ec12990_1245_1_93 Bool.false (nat_lit 589823999) (ec12990_1245_1_196 e)

private theorem ec12990_1245_1_198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1245_1_85 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1245_1_63 e) (ec12990_1245_1_23 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_102 ec12990_1245_1_69) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_181 e (ec12990_1245_1_138 e ec12990_1245_1_25 (ec12990_1245_1_85 e) (ec12990_1245_1_117 e) (ec12990_1245_1_157 e))

private theorem ec12990_1245_1_199 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_102 ec12990_1245_1_69) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_198 e ((ec12990_1245_1_74 e).2.2.2.2.2.2.2.2.2.2.1 (ec12990_1245_1_124 e ec_h0))

private theorem ec12990_1245_1_200 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) ec12990_1245_1_108 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_95 ec12990_1245_1_108) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_144 e ec12990_1245_1_95 ec12990_1245_1_108 Bool.false Bool.false (ec12990_1245_1_197 e)

private theorem ec12990_1245_1_201 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_112 ec12990_1245_1_101) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_144 e ec12990_1245_1_112 ec12990_1245_1_101 Bool.false Bool.false (ec12990_1245_1_145 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec12990_1245_1_18 e)) (ec12990_1245_1_43 e) ec12990_1245_1_90 ec12990_1245_1_84 (ec12990_1245_1_147 e (ec12990_1245_1_18 e) ec12990_1245_1_89 (nat_lit 10) (ec12990_1245_1_140 e ec12990_1245_1_44 (ec12990_1245_1_18 e) (ec12990_1245_1_133 e) (ec12990_1245_1_141 e))) (ec12990_1245_1_138 e ec12990_1245_1_35 (ec12990_1245_1_43 e) (ec12990_1245_1_131 e) (ec12990_1245_1_152 e)) (ec12990_1245_1_29 e).2.1) (ec12990_1245_1_186 e ec_h0)

private theorem ec12990_1245_1_202 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1245_1_45 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1245_1_39 e) ec12990_1245_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_79 ec12990_1245_1_97) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_143 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1245_1_45 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1245_1_39 e) ec12990_1245_1_17) ec12990_1245_1_79 ec12990_1245_1_97 (ec12990_1245_1_147 e (ec12990_1245_1_45 e) ec12990_1245_1_76 (nat_lit 65536) (ec12990_1245_1_140 e ec12990_1245_1_30 (ec12990_1245_1_45 e) (ec12990_1245_1_128 e) (ec12990_1245_1_154 e))) (ec12990_1245_1_191 e)

private theorem ec12990_1245_1_203 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_79 ec12990_1245_1_97) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_202 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec12990_1245_1_39 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec12990_1245_1_12 e) ec12990_1245_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 500))).1)

private theorem ec12990_1245_1_204 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.mul (Nat.succ (nat_lit 8)) ec12990_1245_1_113) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_142 e ec12990_1245_1_113 Bool.true (nat_lit 8) (ec12990_1245_1_203 e)

private theorem ec12990_1245_1_205 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_107 ec12990_1245_1_120) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_144 e ec12990_1245_1_107 ec12990_1245_1_120 Bool.false Bool.false (ec12990_1245_1_145 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1245_1_18 e)) (ec12990_1245_1_23 e) ec12990_1245_1_88 ec12990_1245_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec12990_1245_1_137 e) (ec12990_1245_1_18 e) ec12990_1245_1_88 (ec12990_1245_1_150 e)) (ec12990_1245_1_138 e ec12990_1245_1_28 (ec12990_1245_1_23 e) (ec12990_1245_1_126 e) (ec12990_1245_1_155 e)) (ec12990_1245_1_20 e).1) (ec12990_1245_1_201 e ec_h0)

private theorem ec12990_1245_1_206 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_61 ec12990_1245_1_96) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_178 e (ec12990_1245_1_194 e)

private theorem ec12990_1245_1_207 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) ec12990_1245_1_136 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_129 ec12990_1245_1_136) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_144 e ec12990_1245_1_129 ec12990_1245_1_136 Bool.false Bool.true (ec12990_1245_1_205 e ec_h0)

private theorem ec12990_1245_1_208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_95 ec12990_1245_1_108) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_200 e (ec12990_1245_1_171 e)

private theorem ec12990_1245_1_209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_118 ec12990_1245_1_116) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_185 e ec_h0 (ec12990_1245_1_199 e ec_h0)

private theorem ec12990_1245_1_210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_105 ec12990_1245_1_114) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_177 e ec_h0 (ec12990_1245_1_204 e)

private theorem ec12990_1245_1_211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) ec12990_1245_1_127 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_123 ec12990_1245_1_127) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_144 e ec12990_1245_1_123 ec12990_1245_1_127 Bool.true Bool.false (ec12990_1245_1_210 e ec_h0)

private theorem ec12990_1245_1_212 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_99 ec12990_1245_1_119) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1245_1_190 e (ec12990_1245_1_208 e)

private theorem ec12990_1245_1_213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_123 ec12990_1245_1_127) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_211 e ec_h0 (ec12990_1245_1_209 e ec_h0)

private theorem ec12990_1245_1_214 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1245_1_137 e) (Nat.add ec12990_1245_1_129 ec12990_1245_1_136) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1245_1_207 e ec_h0 (ec12990_1245_1_213 e ec_h0)

private theorem ec12990_1245_1_215 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec12990_1245_1_4 e) (ec12990_1245_1_80 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec12990_1245_1_4 e) (ec12990_1245_1_80 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 243009847428) ec12990_1245_1_47 (ec12990_1245_1_135 e) (Nat.add ec12990_1245_1_134 ec12990_1245_1_149) (ec12990_1245_1_144 e ec12990_1245_1_134 ec12990_1245_1_149 Bool.true Bool.true (ec12990_1245_1_144 e ec12990_1245_1_121 ec12990_1245_1_125 Bool.true Bool.false (ec12990_1245_1_144 e ec12990_1245_1_104 ec12990_1245_1_111 Bool.true Bool.true (ec12990_1245_1_164 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec12990_1245_1_82 e) (ec12990_1245_1_4 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec12990_1245_1_4 e) (ec12990_1245_1_80 e) h) (ec12990_1245_1_124 e ec_h0))) (ec12990_1245_1_206 e)) (ec12990_1245_1_212 e)) (ec12990_1245_1_214 e ec_h0)) ((by decide +kernel))

private theorem ec12990_1337_1_8 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec12990_1337_1_10 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1337_1_8 e ec_h0).2

private theorem ec12990_1337_1_14 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1337_1_10 e ec_h0).1

private theorem ec12990_1337_1_16 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1337_1_10 e ec_h0).2

private theorem ec12990_1337_1_17 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1337_1_16 e ec_h0).1

private theorem ec12990_1337_1_18 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1337_1_16 e ec_h0).2

private theorem ec12990_1337_1_34 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1337_1_27 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec12990_1337_1_27 e)

private theorem ec12990_1337_1_39 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LE.le Real Real.instLE (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_27 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_27 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec12990_1337_1_27 e)

private theorem ec12990_1337_1_61 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1337_1_27 e) ec12990_1337_1_20)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1337_1_27 e) ec12990_1337_1_20)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_1337_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_27 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LE.le Real Real.instLE (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1337_1_27 e) ec12990_1337_1_20) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec12990_1337_1_27 e) ec12990_1337_1_20 ((by decide +kernel))).2

private theorem ec12990_1337_1_62 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1337_1_9 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1337_1_32 (ec12990_1337_1_9 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec12990_1337_1_17 e ec_h0)

private theorem ec12990_1337_1_69 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec12990_1337_1_67)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec12990_1337_1_67)) ec12990_1337_1_67) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec12990_1337_1_67

private theorem ec12990_1337_1_74 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1337_1_70 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_70 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec12990_1337_1_70 e)

private theorem ec12990_1337_1_82 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_1337_1_79 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec12990_1337_1_79 e))) (ec12990_1337_1_79 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec12990_1337_1_79 e)

private theorem ec12990_1337_1_83 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_1337_1_79 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_1337_1_82 e).1

private theorem ec12990_1337_1_88 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec12990_1337_1_40 (ec12990_1337_1_42 e)) (ec12990_1337_1_42 e) Bool.false (nat_lit 200) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec12990_1337_1_40 (ec12990_1337_1_42 e) Bool.false (nat_lit 200) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec12990_1337_1_19)

private theorem ec12990_1337_1_92 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_76 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_9 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_76 e) → @LT.lt Real Real.instLT (ec12990_1337_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1337_1_76 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_9 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1337_1_76 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_1337_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_76 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_9 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_76 e) → @LE.le Real Real.instLE (ec12990_1337_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1337_1_76 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_9 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1337_1_76 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_1337_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_76 e) → @LE.le Real Real.instLE (ec12990_1337_1_76 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_9 e) → @LE.le Real Real.instLE (ec12990_1337_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_76 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_9 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_76 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_9 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)

private theorem ec12990_1337_1_94 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_76 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_9 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_76 e) → @LE.le Real Real.instLE (ec12990_1337_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1337_1_76 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_9 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1337_1_76 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_1337_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_76 e) → @LE.le Real Real.instLE (ec12990_1337_1_76 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_9 e) → @LE.le Real Real.instLE (ec12990_1337_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_76 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_9 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_76 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_9 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_1337_1_92 e).2.2.2.2

private theorem ec12990_1337_1_96 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_77 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LT.lt Real Real.instLT (ec12990_1337_1_77 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_77 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_1337_1_77 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_77 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LE.le Real Real.instLE (ec12990_1337_1_77 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_77 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_1337_1_77 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_27 e) → @LE.le Real Real.instLE (ec12990_1337_1_27 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1337_1_77 e) → @LE.le Real Real.instLE (ec12990_1337_1_77 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_27 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_77 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_27 e) (ec12990_1337_1_77 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_27 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1337_1_77 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_39 e (ec12990_1337_1_77 e)

private theorem ec12990_1337_1_120 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec12990_1337_1_23 (ec12990_1337_1_111 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec12990_1337_1_23 (ec12990_1337_1_111 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_23 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 804) ec12990_1337_1_23 (ec12990_1337_1_111 e)

private theorem ec12990_1337_1_121 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec12990_1337_1_23 (ec12990_1337_1_111 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec12990_1337_1_23 (ec12990_1337_1_111 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_23 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 804) ec12990_1337_1_23 (ec12990_1337_1_111 e)

private theorem ec12990_1337_1_123 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec12990_1337_1_23 (ec12990_1337_1_111 e) ec12990_1337_1_23 (ec12990_1337_1_111 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 804) ec12990_1337_1_23 (ec12990_1337_1_111 e)

private theorem ec12990_1337_1_146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1337_1_27 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1337_1_80 e) (ec12990_1337_1_27 e) (ec12990_1337_1_83 e) (ec12990_1337_1_14 e ec_h0)

private theorem ec12990_1337_1_155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1337_1_42 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1337_1_45 (ec12990_1337_1_42 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec12990_1337_1_45 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec12990_1337_1_45 ec12990_1337_1_32 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec12990_1337_1_26))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec12990_1337_1_26 (ec12990_1337_1_24 e) (ec12990_1337_1_18 e ec_h0).1).1

private theorem ec12990_1337_1_196 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1337_1_76 e) (ec12990_1337_1_9 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1337_1_92 e).1 ((ec12990_1337_1_61 e).1 (ec12990_1337_1_146 e ec_h0)) (ec12990_1337_1_62 e ec_h0)

private theorem ec12990_1337_1_205 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec12990_1337_1_23 (ec12990_1337_1_111 e) ec12990_1337_1_3 (ec12990_1337_1_57 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 804) ec12990_1337_1_23 (ec12990_1337_1_111 e) ec12990_1337_1_3 (ec12990_1337_1_77 e) (ec12990_1337_1_57 e) (ec12990_1337_1_123 e)

private theorem ec12990_1337_1_280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)

private theorem ec12990_1337_1_282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_117 (ec12990_1337_1_278 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)

private theorem ec12990_1337_1_283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)

private theorem ec12990_1337_1_284 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)

private theorem ec12990_1337_1_285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_1337_1_281 e)

private theorem ec12990_1337_1_286 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec12990_1337_1_281 e)

private theorem ec12990_1337_1_287 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_1337_1_281 e)

private theorem ec12990_1337_1_288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_1337_1_281 e)

private theorem ec12990_1337_1_289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec12990_1337_1_281 e)

private theorem ec12990_1337_1_290 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_1337_1_281 e)

private theorem ec12990_1337_1_291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_1337_1_281 e)

private theorem ec12990_1337_1_292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_1337_1_281 e)

private theorem ec12990_1337_1_293 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_1337_1_281 e)

private theorem ec12990_1337_1_294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_1337_1_281 e)

private theorem ec12990_1337_1_295 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_41 e) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_41 e) y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_286 e (ec12990_1337_1_41 e)

private theorem ec12990_1337_1_296 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) ec12990_1337_1_32 ec12990_1337_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec12990_1337_1_32) (Nat.mul n ec12990_1337_1_125) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_294 e ec12990_1337_1_32 ec12990_1337_1_125

private theorem ec12990_1337_1_300 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_115 (ec12990_1337_1_277 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_115 (ec12990_1337_1_105 e) (ec12990_1337_1_277 e) (ec12990_1337_1_282 e)

private theorem ec12990_1337_1_301 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_112 (ec12990_1337_1_276 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_112 (ec12990_1337_1_46 e) (ec12990_1337_1_276 e) (ec12990_1337_1_300 e)

private theorem ec12990_1337_1_302 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (ec12990_1337_1_46 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_112) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_112 (ec12990_1337_1_46 e) (ec12990_1337_1_276 e) (ec12990_1337_1_300 e)

private theorem ec12990_1337_1_303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_110 (ec12990_1337_1_274 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_110 (ec12990_1337_1_85 e) (ec12990_1337_1_274 e) (ec12990_1337_1_301 e)

private theorem ec12990_1337_1_304 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_109 (ec12990_1337_1_273 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_109 (ec12990_1337_1_98 e) (ec12990_1337_1_273 e) (ec12990_1337_1_303 e)

private theorem ec12990_1337_1_305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_105 e) ec12990_1337_1_187 → @Eq Real (ec12990_1337_1_98 e) (ec12990_1337_1_105 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_178 ec12990_1337_1_187) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_289 e (ec12990_1337_1_98 e) (ec12990_1337_1_105 e) ec12990_1337_1_178 ec12990_1337_1_187 (ec12990_1337_1_284 e ec12990_1337_1_109 (ec12990_1337_1_98 e) (ec12990_1337_1_273 e) (ec12990_1337_1_303 e))

private theorem ec12990_1337_1_306 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1337_1_41 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_107) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_107 (ec12990_1337_1_41 e) (ec12990_1337_1_272 e) (ec12990_1337_1_304 e)

private theorem ec12990_1337_1_307 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_107 (ec12990_1337_1_272 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_107 (ec12990_1337_1_41 e) (ec12990_1337_1_272 e) (ec12990_1337_1_304 e)

private theorem ec12990_1337_1_308 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (ec12990_1337_1_41 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_107) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_107 (ec12990_1337_1_41 e) (ec12990_1337_1_272 e) (ec12990_1337_1_304 e)

private theorem ec12990_1337_1_309 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec12990_1337_1_41 e))) (Nat.mul (nat_lit 10) ec12990_1337_1_176) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_288 e (ec12990_1337_1_41 e) ec12990_1337_1_176 (nat_lit 10) (ec12990_1337_1_306 e)

private theorem ec12990_1337_1_310 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_84 e) ec12990_1337_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_41 e) (ec12990_1337_1_84 e)) (Nat.add ec12990_1337_1_175 ec12990_1337_1_142) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_295 e (ec12990_1337_1_84 e) ec12990_1337_1_175 ec12990_1337_1_142 (ec12990_1337_1_308 e)

private theorem ec12990_1337_1_311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_98 e) ec12990_1337_1_180 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_41 e) (ec12990_1337_1_98 e)) (Nat.add ec12990_1337_1_175 ec12990_1337_1_180) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_295 e (ec12990_1337_1_98 e) ec12990_1337_1_175 ec12990_1337_1_180 (ec12990_1337_1_308 e)

private theorem ec12990_1337_1_312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1337_1_114 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_104) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_104 (ec12990_1337_1_114 e) (ec12990_1337_1_268 e) (ec12990_1337_1_307 e)

private theorem ec12990_1337_1_313 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_104 (ec12990_1337_1_268 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_104 (ec12990_1337_1_114 e) (ec12990_1337_1_268 e) (ec12990_1337_1_307 e)

private theorem ec12990_1337_1_314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (ec12990_1337_1_114 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_104) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_104 (ec12990_1337_1_114 e) (ec12990_1337_1_268 e) (ec12990_1337_1_307 e)

private theorem ec12990_1337_1_315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_86 e) ec12990_1337_1_169 → @Eq Real (ec12990_1337_1_86 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec12990_1337_1_41 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_179 ec12990_1337_1_169) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_285 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec12990_1337_1_41 e)) (ec12990_1337_1_86 e) ec12990_1337_1_179 ec12990_1337_1_169 (ec12990_1337_1_309 e)

private theorem ec12990_1337_1_316 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1337_1_98 e) (ec12990_1337_1_105 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_178 ec12990_1337_1_187) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_305 e (ec12990_1337_1_283 e ec12990_1337_1_115 (ec12990_1337_1_105 e) (ec12990_1337_1_277 e) (ec12990_1337_1_282 e))

private theorem ec12990_1337_1_317 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_178 ec12990_1337_1_187) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_316 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec12990_1337_1_95 e) (ec12990_1337_1_102 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec12990_1337_1_63 e) (ec12990_1337_1_0 e)))

private theorem ec12990_1337_1_318 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_48 e (ec12990_1337_1_98 e)) ec12990_1337_1_228 → @Eq Real (ec12990_1337_1_114 e) (ec12990_1337_1_48 e (ec12990_1337_1_98 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_173 ec12990_1337_1_228) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_289 e (ec12990_1337_1_114 e) (ec12990_1337_1_48 e (ec12990_1337_1_98 e)) ec12990_1337_1_173 ec12990_1337_1_228 (ec12990_1337_1_312 e)

private theorem ec12990_1337_1_319 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_101 (ec12990_1337_1_267 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_101 (ec12990_1337_1_21 e) (ec12990_1337_1_267 e) (ec12990_1337_1_313 e)

private theorem ec12990_1337_1_320 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1337_1_21 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_101 (ec12990_1337_1_21 e) (ec12990_1337_1_267 e) (ec12990_1337_1_313 e)

private theorem ec12990_1337_1_321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (ec12990_1337_1_21 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_101 (ec12990_1337_1_21 e) (ec12990_1337_1_267 e) (ec12990_1337_1_313 e)

private theorem ec12990_1337_1_322 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1337_1_85 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_1337_1_46 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_186 ec12990_1337_1_182) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_285 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_1337_1_46 e)) (ec12990_1337_1_85 e) ec12990_1337_1_186 ec12990_1337_1_182 (ec12990_1337_1_288 e (ec12990_1337_1_46 e) ec12990_1337_1_183 (nat_lit 1000) (ec12990_1337_1_284 e ec12990_1337_1_112 (ec12990_1337_1_46 e) (ec12990_1337_1_276 e) (ec12990_1337_1_300 e))) (ec12990_1337_1_283 e ec12990_1337_1_110 (ec12990_1337_1_85 e) (ec12990_1337_1_274 e) (ec12990_1337_1_301 e))

private theorem ec12990_1337_1_323 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_186 ec12990_1337_1_182) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_322 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec12990_1337_1_30 e) ec12990_1337_1_22 ((by decide +kernel))).2.2.1

private theorem ec12990_1337_1_324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec12990_1337_1_229) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_229 Bool.false (nat_lit 12799) (ec12990_1337_1_317 e)

private theorem ec12990_1337_1_325 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1337_1_86 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_97) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_97 (ec12990_1337_1_86 e) (ec12990_1337_1_265 e) (ec12990_1337_1_319 e)

private theorem ec12990_1337_1_326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_97 (ec12990_1337_1_265 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_97 (ec12990_1337_1_86 e) (ec12990_1337_1_265 e) (ec12990_1337_1_319 e)

private theorem ec12990_1337_1_327 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (ec12990_1337_1_86 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_97) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_97 (ec12990_1337_1_86 e) (ec12990_1337_1_265 e) (ec12990_1337_1_319 e)

private theorem ec12990_1337_1_328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 6710886399)) ec12990_1337_1_231) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_231 Bool.false (nat_lit 6710886399) (ec12990_1337_1_323 e)

private theorem ec12990_1337_1_329 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_256 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_232 ec12990_1337_1_256) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_232 ec12990_1337_1_256 Bool.false Bool.false (ec12990_1337_1_324 e)

private theorem ec12990_1337_1_330 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1337_1_21 e)) ec12990_1337_1_171 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_86 e) (ec12990_1337_1_21 e))) (Nat.add ec12990_1337_1_170 ec12990_1337_1_171) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec12990_1337_1_281 e) (ec12990_1337_1_86 e) (ec12990_1337_1_21 e) ec12990_1337_1_170 ec12990_1337_1_171 (ec12990_1337_1_325 e)

private theorem ec12990_1337_1_331 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_227 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_234 ec12990_1337_1_227) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_234 ec12990_1337_1_227 Bool.false Bool.false (ec12990_1337_1_328 e)

private theorem ec12990_1337_1_332 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (ec12990_1337_1_103 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_93) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_93 (ec12990_1337_1_103 e) (ec12990_1337_1_262 e) (ec12990_1337_1_326 e)

private theorem ec12990_1337_1_333 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_93 (ec12990_1337_1_262 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_93 (ec12990_1337_1_103 e) (ec12990_1337_1_262 e) (ec12990_1337_1_326 e)

private theorem ec12990_1337_1_334 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1337_1_103 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_93) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_93 (ec12990_1337_1_103 e) (ec12990_1337_1_262 e) (ec12990_1337_1_326 e)

private theorem ec12990_1337_1_335 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_114 e) ec12990_1337_1_174 → @LT.lt Real Real.instLT (ec12990_1337_1_103 e) (ec12990_1337_1_114 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_166 ec12990_1337_1_174) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_290 e (ec12990_1337_1_103 e) (ec12990_1337_1_114 e) ec12990_1337_1_166 ec12990_1337_1_174 (ec12990_1337_1_334 e)

private theorem ec12990_1337_1_336 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1337_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_91) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_91 ec12990_1337_1_11 (ec12990_1337_1_259 e) (ec12990_1337_1_333 e)

private theorem ec12990_1337_1_337 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) ec12990_1337_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_91) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_91 ec12990_1337_1_11 (ec12990_1337_1_259 e) (ec12990_1337_1_333 e)

private theorem ec12990_1337_1_338 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_91 (ec12990_1337_1_259 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_91 ec12990_1337_1_11 (ec12990_1337_1_259 e) (ec12990_1337_1_333 e)

private theorem ec12990_1337_1_339 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_1337_1_11) (Nat.mul (nat_lit 2) ec12990_1337_1_163) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_294 e ec12990_1337_1_11 ec12990_1337_1_163 (nat_lit 2) (ec12990_1337_1_337 e)

private theorem ec12990_1337_1_340 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec12990_1337_1_11)) (Nat.mul (nat_lit 256) ec12990_1337_1_164) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_288 e ec12990_1337_1_11 ec12990_1337_1_164 (nat_lit 256) (ec12990_1337_1_336 e)

private theorem ec12990_1337_1_341 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (ec12990_1337_1_79 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_87) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_87 (ec12990_1337_1_79 e) (ec12990_1337_1_254 e) (ec12990_1337_1_338 e)

private theorem ec12990_1337_1_342 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1337_1_79 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_87) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_87 (ec12990_1337_1_79 e) (ec12990_1337_1_254 e) (ec12990_1337_1_338 e)

private theorem ec12990_1337_1_343 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_87 (ec12990_1337_1_254 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_87 (ec12990_1337_1_79 e) (ec12990_1337_1_254 e) (ec12990_1337_1_338 e)

private theorem ec12990_1337_1_344 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_41 e) (ec12990_1337_1_98 e)) (Nat.add ec12990_1337_1_175 ec12990_1337_1_180) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_311 e (ec12990_1337_1_283 e ec12990_1337_1_109 (ec12990_1337_1_98 e) (ec12990_1337_1_273 e) (ec12990_1337_1_303 e))

private theorem ec12990_1337_1_345 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec12990_1337_1_73) ec12990_1337_1_139 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec12990_1337_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec12990_1337_1_73) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_168 ec12990_1337_1_139) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_293 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec12990_1337_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec12990_1337_1_73) ec12990_1337_1_168 ec12990_1337_1_139 (ec12990_1337_1_340 e)

private theorem ec12990_1337_1_346 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) ec12990_1337_1_43 ec12990_1337_1_128 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_79 e) ec12990_1337_1_43) (Nat.add ec12990_1337_1_162 ec12990_1337_1_128) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_286 e (ec12990_1337_1_79 e) ec12990_1337_1_43 ec12990_1337_1_162 ec12990_1337_1_128 (ec12990_1337_1_341 e)

private theorem ec12990_1337_1_347 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_89 e) ec12990_1337_1_157 → @Eq Real (ec12990_1337_1_89 e) (ec12990_1337_1_79 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_161 ec12990_1337_1_157) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_285 e (ec12990_1337_1_79 e) (ec12990_1337_1_89 e) ec12990_1337_1_161 ec12990_1337_1_157 (ec12990_1337_1_342 e)

private theorem ec12990_1337_1_348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_78 (ec12990_1337_1_253 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_78 ec12990_1337_1_12 (ec12990_1337_1_253 e) (ec12990_1337_1_343 e)

private theorem ec12990_1337_1_349 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1337_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_78) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_78 ec12990_1337_1_12 (ec12990_1337_1_253 e) (ec12990_1337_1_343 e)

private theorem ec12990_1337_1_350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) ec12990_1337_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_78) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_78 ec12990_1337_1_12 (ec12990_1337_1_253 e) (ec12990_1337_1_343 e)

private theorem ec12990_1337_1_351 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_1337_1_11) ec12990_1337_1_165 → @Eq Real ec12990_1337_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_1337_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_160 ec12990_1337_1_165) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_289 e ec12990_1337_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_1337_1_11) ec12990_1337_1_160 ec12990_1337_1_165 (ec12990_1337_1_349 e)

private theorem ec12990_1337_1_352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1337_1_89 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_72) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_72 (ec12990_1337_1_89 e) (ec12990_1337_1_250 e) (ec12990_1337_1_348 e)

private theorem ec12990_1337_1_353 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (ec12990_1337_1_89 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_72) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_72 (ec12990_1337_1_89 e) (ec12990_1337_1_250 e) (ec12990_1337_1_348 e)

private theorem ec12990_1337_1_354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_72 (ec12990_1337_1_250 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_72 (ec12990_1337_1_89 e) (ec12990_1337_1_250 e) (ec12990_1337_1_348 e)

private theorem ec12990_1337_1_355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_41 e) ec12990_1337_1_175 → @LE.le Real Real.instLE (ec12990_1337_1_89 e) (ec12990_1337_1_41 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_158 ec12990_1337_1_175) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_293 e (ec12990_1337_1_89 e) (ec12990_1337_1_41 e) ec12990_1337_1_158 ec12990_1337_1_175 (ec12990_1337_1_352 e)

private theorem ec12990_1337_1_356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_68 (ec12990_1337_1_245 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_68 ec12990_1337_1_13 (ec12990_1337_1_245 e) (ec12990_1337_1_354 e)

private theorem ec12990_1337_1_357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) ec12990_1337_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_68) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_68 ec12990_1337_1_13 (ec12990_1337_1_245 e) (ec12990_1337_1_354 e)

private theorem ec12990_1337_1_358 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1337_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_68) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_68 ec12990_1337_1_13 (ec12990_1337_1_245 e) (ec12990_1337_1_354 e)

private theorem ec12990_1337_1_359 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec12990_1337_1_13) (Nat.mul (nat_lit 3) ec12990_1337_1_154) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_294 e ec12990_1337_1_13 ec12990_1337_1_154 (nat_lit 3) (ec12990_1337_1_357 e)

private theorem ec12990_1337_1_360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) ec12990_1337_1_73 ec12990_1337_1_134 → @Eq Real ec12990_1337_1_13 ec12990_1337_1_73 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_153 ec12990_1337_1_134) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_289 e ec12990_1337_1_13 ec12990_1337_1_73 ec12990_1337_1_153 ec12990_1337_1_134 (ec12990_1337_1_358 e)

private theorem ec12990_1337_1_361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) ec12990_1337_1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_64) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_64 ec12990_1337_1_67 (ec12990_1337_1_240 e) (ec12990_1337_1_356 e)

private theorem ec12990_1337_1_362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1337_1_67) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_64) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_64 ec12990_1337_1_67 (ec12990_1337_1_240 e) (ec12990_1337_1_356 e)

private theorem ec12990_1337_1_363 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_64 (ec12990_1337_1_240 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_64 ec12990_1337_1_67 (ec12990_1337_1_240 e) (ec12990_1337_1_356 e)

private theorem ec12990_1337_1_364 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) ec12990_1337_1_12 ec12990_1337_1_159 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec12990_1337_1_28 ec12990_1337_1_12) (Nat.add ec12990_1337_1_156 ec12990_1337_1_159) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_286 e ec12990_1337_1_28 ec12990_1337_1_12 ec12990_1337_1_156 ec12990_1337_1_159 (ec12990_1337_1_359 e)

private theorem ec12990_1337_1_365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) ec12990_1337_1_75 ec12990_1337_1_148 → @Eq Real ec12990_1337_1_75 ec12990_1337_1_67 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_151 ec12990_1337_1_148) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_285 e ec12990_1337_1_67 ec12990_1337_1_75 ec12990_1337_1_151 ec12990_1337_1_148 (ec12990_1337_1_362 e)

private theorem ec12990_1337_1_366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_60 (ec12990_1337_1_235 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_60 ec12990_1337_1_15 (ec12990_1337_1_235 e) (ec12990_1337_1_363 e)

private theorem ec12990_1337_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1337_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_60 ec12990_1337_1_15 (ec12990_1337_1_235 e) (ec12990_1337_1_363 e)

private theorem ec12990_1337_1_368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) ec12990_1337_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_60 ec12990_1337_1_15 (ec12990_1337_1_235 e) (ec12990_1337_1_363 e)

private theorem ec12990_1337_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1337_1_75) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_59) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_59 ec12990_1337_1_75 (ec12990_1337_1_222 e) (ec12990_1337_1_366 e)

private theorem ec12990_1337_1_370 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) ec12990_1337_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_59) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_59 ec12990_1337_1_75 (ec12990_1337_1_222 e) (ec12990_1337_1_366 e)

private theorem ec12990_1337_1_371 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_59 (ec12990_1337_1_222 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_59 ec12990_1337_1_75 (ec12990_1337_1_222 e) (ec12990_1337_1_366 e)

private theorem ec12990_1337_1_372 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec12990_1337_1_28 ec12990_1337_1_12) ec12990_1337_1_208 → @Eq Real ec12990_1337_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec12990_1337_1_28 ec12990_1337_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_150 ec12990_1337_1_208) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_289 e ec12990_1337_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec12990_1337_1_28 ec12990_1337_1_12) ec12990_1337_1_150 ec12990_1337_1_208 (ec12990_1337_1_367 e)

private theorem ec12990_1337_1_373 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1337_1_86 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec12990_1337_1_41 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_179 ec12990_1337_1_169) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_315 e (ec12990_1337_1_327 e)

private theorem ec12990_1337_1_374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_179 ec12990_1337_1_169) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_373 e (ec12990_1337_1_61 e).2.1

private theorem ec12990_1337_1_375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (ec12990_1337_1_52 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_53) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_53 (ec12990_1337_1_52 e) (ec12990_1337_1_204 e) (ec12990_1337_1_371 e)

private theorem ec12990_1337_1_376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1337_1_52 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_53) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_53 (ec12990_1337_1_52 e) (ec12990_1337_1_204 e) (ec12990_1337_1_371 e)

private theorem ec12990_1337_1_377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_53 (ec12990_1337_1_204 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_53 (ec12990_1337_1_52 e) (ec12990_1337_1_204 e) (ec12990_1337_1_371 e)

private theorem ec12990_1337_1_378 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_46 e) ec12990_1337_1_185 → @LE.le Real Real.instLE ec12990_1337_1_75 (ec12990_1337_1_46 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_147 ec12990_1337_1_185) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_293 e ec12990_1337_1_75 (ec12990_1337_1_46 e) ec12990_1337_1_147 ec12990_1337_1_185 (ec12990_1337_1_369 e)

private theorem ec12990_1337_1_379 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec12990_1337_1_226) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_226 Bool.false (nat_lit 12799) (ec12990_1337_1_374 e)

private theorem ec12990_1337_1_380 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (ec12990_1337_1_84 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_47) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_47 (ec12990_1337_1_84 e) (ec12990_1337_1_189 e) (ec12990_1337_1_377 e)

private theorem ec12990_1337_1_381 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_47 (ec12990_1337_1_189 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_47 (ec12990_1337_1_84 e) (ec12990_1337_1_189 e) (ec12990_1337_1_377 e)

private theorem ec12990_1337_1_382 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1337_1_84 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_47) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_47 (ec12990_1337_1_84 e) (ec12990_1337_1_189 e) (ec12990_1337_1_377 e)

private theorem ec12990_1337_1_383 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) ec12990_1337_1_15 ec12990_1337_1_149 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_52 e) ec12990_1337_1_15) (Nat.add ec12990_1337_1_144 ec12990_1337_1_149) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_286 e (ec12990_1337_1_52 e) ec12990_1337_1_15 ec12990_1337_1_144 ec12990_1337_1_149 (ec12990_1337_1_375 e)

private theorem ec12990_1337_1_384 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_46 e) ec12990_1337_1_185 → @LE.le Real Real.instLE (ec12990_1337_1_52 e) (ec12990_1337_1_46 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_145 ec12990_1337_1_185) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_293 e (ec12990_1337_1_52 e) (ec12990_1337_1_46 e) ec12990_1337_1_145 ec12990_1337_1_185 (ec12990_1337_1_376 e)

private theorem ec12990_1337_1_385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_1337_1_103 e) (ec12990_1337_1_114 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_166 ec12990_1337_1_174) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_335 e (ec12990_1337_1_314 e)

private theorem ec12990_1337_1_386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_86 e) (ec12990_1337_1_21 e))) (Nat.add ec12990_1337_1_170 ec12990_1337_1_171) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_330 e (ec12990_1337_1_320 e)

private theorem ec12990_1337_1_387 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1337_1_108 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_36) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_36 (ec12990_1337_1_108 e) ec12990_1337_1_132 (ec12990_1337_1_381 e)

private theorem ec12990_1337_1_388 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_36 ec12990_1337_1_132 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_36 (ec12990_1337_1_108 e) ec12990_1337_1_132 (ec12990_1337_1_381 e)

private theorem ec12990_1337_1_389 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (ec12990_1337_1_108 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_36) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_36 (ec12990_1337_1_108 e) ec12990_1337_1_132 (ec12990_1337_1_381 e)

private theorem ec12990_1337_1_390 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_52 e) ec12990_1337_1_15) ec12990_1337_1_197 → @Eq Real (ec12990_1337_1_84 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_52 e) ec12990_1337_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_143 ec12990_1337_1_197) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_289 e (ec12990_1337_1_84 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_52 e) ec12990_1337_1_15) ec12990_1337_1_143 ec12990_1337_1_197 (ec12990_1337_1_382 e)

private theorem ec12990_1337_1_391 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_103 e) ec12990_1337_1_167 → @Eq Real (ec12990_1337_1_103 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_86 e) (ec12990_1337_1_21 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_224 ec12990_1337_1_167) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_285 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_86 e) (ec12990_1337_1_21 e)) (ec12990_1337_1_103 e) ec12990_1337_1_224 ec12990_1337_1_167 (ec12990_1337_1_386 e)

private theorem ec12990_1337_1_392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_25 ec12990_1337_1_81 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_25 ec12990_1337_1_73 ec12990_1337_1_81 (ec12990_1337_1_388 e)

private theorem ec12990_1337_1_393 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) ec12990_1337_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_25) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_25 ec12990_1337_1_73 ec12990_1337_1_81 (ec12990_1337_1_388 e)

private theorem ec12990_1337_1_394 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1337_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_25) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_25 ec12990_1337_1_73 ec12990_1337_1_81 (ec12990_1337_1_388 e)

private theorem ec12990_1337_1_395 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_48 e (ec12990_1337_1_84 e)) ec12990_1337_1_209 → @Eq Real (ec12990_1337_1_108 e) (ec12990_1337_1_48 e (ec12990_1337_1_84 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_140 ec12990_1337_1_209) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_289 e (ec12990_1337_1_108 e) (ec12990_1337_1_48 e (ec12990_1337_1_84 e)) ec12990_1337_1_140 ec12990_1337_1_209 (ec12990_1337_1_387 e)

private theorem ec12990_1337_1_396 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_7 ec12990_1337_1_54 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_7 ec12990_1337_1_44 ec12990_1337_1_54 (ec12990_1337_1_392 e)

private theorem ec12990_1337_1_397 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1337_1_44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_7 ec12990_1337_1_44 ec12990_1337_1_54 (ec12990_1337_1_392 e)

private theorem ec12990_1337_1_398 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) ec12990_1337_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_7 ec12990_1337_1_44 ec12990_1337_1_54 (ec12990_1337_1_392 e)

private theorem ec12990_1337_1_399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec12990_1337_1_73) (Nat.mul (nat_lit 595) ec12990_1337_1_134) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_294 e ec12990_1337_1_73 ec12990_1337_1_134 (nat_lit 595) (ec12990_1337_1_393 e)

private theorem ec12990_1337_1_400 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1337_1_73)) (Nat.mul (nat_lit 100) ec12990_1337_1_133) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_288 e ec12990_1337_1_73 ec12990_1337_1_133 (nat_lit 100) (ec12990_1337_1_394 e)

private theorem ec12990_1337_1_401 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec12990_1337_1_75 (ec12990_1337_1_46 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_147 ec12990_1337_1_185) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_378 e (ec12990_1337_1_302 e)

private theorem ec12990_1337_1_402 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_147 ec12990_1337_1_185) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_401 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec12990_1337_1_71 (ec12990_1337_1_30 e) (ec12990_1337_1_8 e ec_h0).1 ec12990_1337_1_69.1)

private theorem ec12990_1337_1_403 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1337_1_114 e) (ec12990_1337_1_48 e (ec12990_1337_1_98 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_173 ec12990_1337_1_228) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_318 e (ec12990_1337_1_344 e)

private theorem ec12990_1337_1_404 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1337_1_89 e) (ec12990_1337_1_41 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_158 ec12990_1337_1_175) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_355 e (ec12990_1337_1_308 e)

private theorem ec12990_1337_1_405 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) ec12990_1337_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e (nat_lit 1) ec12990_1337_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2764912037716400)) (ec12990_1337_1_396 e)

private theorem ec12990_1337_1_406 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1337_1_32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e (nat_lit 1) ec12990_1337_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2764912037716400)) (ec12990_1337_1_396 e)

private theorem ec12990_1337_1_407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_158 ec12990_1337_1_175) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_404 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec12990_1337_1_80 e) (ec12990_1337_1_27 e) (ec12990_1337_1_14 e ec_h0) (ec12990_1337_1_83 e))

private theorem ec12990_1337_1_408 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (ec12990_1337_1_21 e) ec12990_1337_1_172 → @LE.le Real Real.instLE ec12990_1337_1_44 (ec12990_1337_1_21 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_127 ec12990_1337_1_172) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_293 e ec12990_1337_1_44 (ec12990_1337_1_21 e) ec12990_1337_1_127 ec12990_1337_1_172 (ec12990_1337_1_397 e)

private theorem ec12990_1337_1_409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_1337_1_32) ec12990_1337_1_126 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1337_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_1337_1_32) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_137 ec12990_1337_1_126) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_290 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1337_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_1337_1_32) ec12990_1337_1_137 ec12990_1337_1_126 (ec12990_1337_1_400 e)

private theorem ec12990_1337_1_410 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1337_1_52 e) (ec12990_1337_1_46 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_145 ec12990_1337_1_185) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_384 e (ec12990_1337_1_302 e)

private theorem ec12990_1337_1_411 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 6710886387199)) ec12990_1337_1_217) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_287 e ec12990_1337_1_217 Bool.false (nat_lit 6710886387199) (ec12990_1337_1_402 e ec_h0)

private theorem ec12990_1337_1_412 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_145 ec12990_1337_1_185) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_410 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec12990_1337_1_42 e) (ec12990_1337_1_30 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec12990_1337_1_24 e) (ec12990_1337_1_6 e) (ec12990_1337_1_18 e ec_h0).2) (ec12990_1337_1_155 e ec_h0))

private theorem ec12990_1337_1_413 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1337_1_44 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add (nat_lit 0) ec12990_1337_1_131) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_285 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1337_1_44 (nat_lit 0) ec12990_1337_1_131 (ec12990_1337_1_292 e) (ec12990_1337_1_398 e)

private theorem ec12990_1337_1_414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add (nat_lit 0) ec12990_1337_1_131) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_413 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec12990_1337_1_415 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_1337_1_32) (Nat.mul (nat_lit 70) ec12990_1337_1_125) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_296 e (nat_lit 70) (ec12990_1337_1_405 e)

private theorem ec12990_1337_1_416 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_1337_1_32) (Nat.mul (nat_lit 1048576) ec12990_1337_1_125) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_296 e (nat_lit 1048576) (ec12990_1337_1_405 e)

private theorem ec12990_1337_1_417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1337_1_32)) (Nat.mul (nat_lit 100) ec12990_1337_1_124) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_288 e ec12990_1337_1_32 ec12990_1337_1_124 (nat_lit 100) (ec12990_1337_1_406 e)

private theorem ec12990_1337_1_418 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1337_1_105 e) (ec12990_1337_1_108 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_188 ec12990_1337_1_138) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_289 e (ec12990_1337_1_105 e) (ec12990_1337_1_108 e) ec12990_1337_1_188 ec12990_1337_1_138 (ec12990_1337_1_284 e ec12990_1337_1_115 (ec12990_1337_1_105 e) (ec12990_1337_1_277 e) (ec12990_1337_1_282 e)) (ec12990_1337_1_389 e)

private theorem ec12990_1337_1_419 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 102399)) ec12990_1337_1_219) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_287 e ec12990_1337_1_219 Bool.false (nat_lit 102399) (ec12990_1337_1_407 e ec_h0)

private theorem ec12990_1337_1_420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_188 ec12990_1337_1_138) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_418 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec12990_1337_1_102 e) (ec12990_1337_1_106 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec12990_1337_1_27 e) (ec12990_1337_1_70 e) (ec12990_1337_1_77 e) (ec12990_1337_1_102 e) (ec12990_1337_1_106 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec12990_1337_1_58 e (ec12990_1337_1_70 e)) (ec12990_1337_1_102 e) (ec12990_1337_1_116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec12990_1337_1_27 e) (ec12990_1337_1_70 e) (ec12990_1337_1_65 e) (ec12990_1337_1_100 e) (ec12990_1337_1_116 e) (ec12990_1337_1_34 e) (ec12990_1337_1_74 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec12990_1337_1_27 e) ec12990_1337_1_32 (ec12990_1337_1_100 e) (ec12990_1337_1_100 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec12990_1337_1_100 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec12990_1337_1_70 e) (ec12990_1337_1_27 e) (ec12990_1337_1_100 e) (ec12990_1337_1_65 e) (ec12990_1337_1_116 e) (ec12990_1337_1_74 e) (ec12990_1337_1_34 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec12990_1337_1_27 e) (ec12990_1337_1_100 e) ec12990_1337_1_32 (ec12990_1337_1_100 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec12990_1337_1_100 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec12990_1337_1_106 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec12990_1337_1_19 (ec12990_1337_1_24 e))))

private theorem ec12990_1337_1_421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec12990_1337_1_214) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_287 e ec12990_1337_1_214 Bool.false (nat_lit 12799) (ec12990_1337_1_412 e ec_h0)

private theorem ec12990_1337_1_422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1337_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add (nat_lit 0) ec12990_1337_1_125) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_290 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1337_1_32 (nat_lit 0) ec12990_1337_1_125 (ec12990_1337_1_292 e) (ec12990_1337_1_405 e)

private theorem ec12990_1337_1_423 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add (nat_lit 0) ec12990_1337_1_125) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_422 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec12990_1337_1_424 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec12990_1337_1_135) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_135 Bool.false (nat_lit 12799) (ec12990_1337_1_414 e)

private theorem ec12990_1337_1_425 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_252 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_220 ec12990_1337_1_252) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_291 e ec12990_1337_1_220 ec12990_1337_1_252 Bool.false Bool.false (ec12990_1337_1_411 e ec_h0)

private theorem ec12990_1337_1_426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) ec12990_1337_1_67 ec12990_1337_1_152 → @Eq Real ec12990_1337_1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1337_1_32) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_130 ec12990_1337_1_152) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_285 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1337_1_32) ec12990_1337_1_67 ec12990_1337_1_130 ec12990_1337_1_152 (ec12990_1337_1_417 e)

private theorem ec12990_1337_1_427 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_207 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_221 ec12990_1337_1_207) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_291 e ec12990_1337_1_221 ec12990_1337_1_207 Bool.false Bool.false (ec12990_1337_1_419 e ec_h0)

private theorem ec12990_1337_1_428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec12990_1337_1_212) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_212 Bool.false (nat_lit 12799) (ec12990_1337_1_420 e)

private theorem ec12990_1337_1_429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 670981264469069)) ec12990_1337_1_129) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_129 Bool.true (nat_lit 670981264469069) (ec12990_1337_1_423 e)

private theorem ec12990_1337_1_430 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_192 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_218 ec12990_1337_1_192) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_291 e ec12990_1337_1_218 ec12990_1337_1_192 Bool.false Bool.true (ec12990_1337_1_421 e ec_h0)

private theorem ec12990_1337_1_431 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_141 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_136 ec12990_1337_1_141) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_136 ec12990_1337_1_141 Bool.true Bool.false (ec12990_1337_1_429 e)

private theorem ec12990_1337_1_432 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_239 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_215 ec12990_1337_1_239) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_215 ec12990_1337_1_239 Bool.false Bool.false (ec12990_1337_1_428 e)

private theorem ec12990_1337_1_433 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_41 e) (ec12990_1337_1_84 e)) (Nat.add ec12990_1337_1_175 ec12990_1337_1_142) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_310 e (ec12990_1337_1_380 e)

private theorem ec12990_1337_1_434 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1337_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_1337_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_160 ec12990_1337_1_165) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_351 e (ec12990_1337_1_339 e)

private theorem ec12990_1337_1_435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_160 ec12990_1337_1_165) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_434 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) ((by decide +kernel)))

private theorem ec12990_1337_1_436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec12990_1337_1_213) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_213 Bool.false (nat_lit 12799) (ec12990_1337_1_435 e)

private theorem ec12990_1337_1_437 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1337_1_89 e) (ec12990_1337_1_79 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_161 ec12990_1337_1_157) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_347 e (ec12990_1337_1_353 e)

private theorem ec12990_1337_1_438 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_161 ec12990_1337_1_157) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_437 e (ec12990_1337_1_82 e).2

private theorem ec12990_1337_1_439 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_206 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_216 ec12990_1337_1_206) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_216 ec12990_1337_1_206 Bool.false Bool.false (ec12990_1337_1_436 e)

private theorem ec12990_1337_1_440 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 102399)) ec12990_1337_1_210) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_210 Bool.false (nat_lit 102399) (ec12990_1337_1_438 e)

private theorem ec12990_1337_1_441 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_234 ec12990_1337_1_227) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_331 e (ec12990_1337_1_379 e)

private theorem ec12990_1337_1_442 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec12990_1337_1_28 ec12990_1337_1_12) (Nat.add ec12990_1337_1_156 ec12990_1337_1_159) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_364 e (ec12990_1337_1_350 e)

private theorem ec12990_1337_1_443 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec12990_1337_1_44 (ec12990_1337_1_21 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_127 ec12990_1337_1_172) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_408 e (ec12990_1337_1_321 e)

private theorem ec12990_1337_1_444 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_127 ec12990_1337_1_172) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_443 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec12990_1337_1_32 (ec12990_1337_1_9 e) (ec12990_1337_1_17 e ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec12990_1337_1_445 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1337_1_103 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_86 e) (ec12990_1337_1_21 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_224 ec12990_1337_1_167) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_391 e (ec12990_1337_1_332 e)

private theorem ec12990_1337_1_446 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_224 ec12990_1337_1_167) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_445 e ((ec12990_1337_1_94 e).2.2.2.2.2.2.1 (ec12990_1337_1_196 e ec_h0))

private theorem ec12990_1337_1_447 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec12990_1337_1_202) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_287 e ec12990_1337_1_202 Bool.false (nat_lit 12799) (ec12990_1337_1_444 e ec_h0)

private theorem ec12990_1337_1_448 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec12990_1337_1_243) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_287 e ec12990_1337_1_243 Bool.false (nat_lit 12799) (ec12990_1337_1_446 e ec_h0)

private theorem ec12990_1337_1_449 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_261 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_244 ec12990_1337_1_261) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_291 e ec12990_1337_1_244 ec12990_1337_1_261 Bool.false Bool.true (ec12990_1337_1_448 e ec_h0)

private theorem ec12990_1337_1_450 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1337_1_75 ec12990_1337_1_67 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_151 ec12990_1337_1_148) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_365 e (ec12990_1337_1_370 e)

private theorem ec12990_1337_1_451 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_151 ec12990_1337_1_148) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_450 e ec12990_1337_1_69.2

private theorem ec12990_1337_1_452 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec12990_1337_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec12990_1337_1_73) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_168 ec12990_1337_1_139) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_345 e (ec12990_1337_1_399 e)

private theorem ec12990_1337_1_453 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_168 ec12990_1337_1_139) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_452 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec12990_1337_1_454 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 6710886387199)) ec12990_1337_1_200) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_200 Bool.false (nat_lit 6710886387199) (ec12990_1337_1_451 e)

private theorem ec12990_1337_1_455 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 99)) ec12990_1337_1_203) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_203 Bool.false (nat_lit 99) (ec12990_1337_1_453 e)

private theorem ec12990_1337_1_456 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_52 e) ec12990_1337_1_15) (Nat.add ec12990_1337_1_144 ec12990_1337_1_149) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_383 e (ec12990_1337_1_368 e)

private theorem ec12990_1337_1_457 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_79 e) ec12990_1337_1_43) (Nat.add ec12990_1337_1_162 ec12990_1337_1_128) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_346 e (ec12990_1337_1_416 e)

private theorem ec12990_1337_1_458 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_211 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_201 ec12990_1337_1_211) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_201 ec12990_1337_1_211 Bool.false Bool.false (ec12990_1337_1_454 e)

private theorem ec12990_1337_1_459 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1337_1_13 ec12990_1337_1_73 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_153 ec12990_1337_1_134) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_360 e (ec12990_1337_1_393 e)

private theorem ec12990_1337_1_460 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_153 ec12990_1337_1_134) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_459 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec12990_1337_1_461 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 38399)) ec12990_1337_1_195) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_195 Bool.false (nat_lit 38399) (ec12990_1337_1_460 e)

private theorem ec12990_1337_1_462 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_251 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_198 ec12990_1337_1_251) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_198 ec12990_1337_1_251 Bool.false Bool.false (ec12990_1337_1_461 e)

private theorem ec12990_1337_1_463 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1337_1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1337_1_32) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_130 ec12990_1337_1_152) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_426 e (ec12990_1337_1_361 e)

private theorem ec12990_1337_1_464 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_130 ec12990_1337_1_152) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_463 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec12990_1337_1_67 ec12990_1337_1_32 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))

private theorem ec12990_1337_1_465 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 6710886387199)) ec12990_1337_1_193) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_193 Bool.false (nat_lit 6710886387199) (ec12990_1337_1_464 e)

private theorem ec12990_1337_1_466 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_255 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_194 ec12990_1337_1_255) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_194 ec12990_1337_1_255 Bool.false Bool.false (ec12990_1337_1_465 e)

private theorem ec12990_1337_1_467 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1337_1_85 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_79 e) ec12990_1337_1_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_184 ec12990_1337_1_199) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_290 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1337_1_85 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_79 e) ec12990_1337_1_43) ec12990_1337_1_184 ec12990_1337_1_199 (ec12990_1337_1_288 e (ec12990_1337_1_85 e) ec12990_1337_1_181 (nat_lit 65536) (ec12990_1337_1_284 e ec12990_1337_1_110 (ec12990_1337_1_85 e) (ec12990_1337_1_274 e) (ec12990_1337_1_301 e))) (ec12990_1337_1_457 e)

private theorem ec12990_1337_1_468 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_184 ec12990_1337_1_199) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_467 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec12990_1337_1_79 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec12990_1337_1_30 e) ec12990_1337_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 500))).1)

private theorem ec12990_1337_1_469 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 102399)) ec12990_1337_1_241) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_241 Bool.true (nat_lit 102399) (ec12990_1337_1_468 e)

private theorem ec12990_1337_1_470 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_257 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_242 ec12990_1337_1_257) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_242 ec12990_1337_1_257 Bool.true Bool.false (ec12990_1337_1_469 e)

private theorem ec12990_1337_1_471 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1337_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_1337_1_32) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_137 ec12990_1337_1_126) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_409 e (ec12990_1337_1_415 e)

private theorem ec12990_1337_1_472 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_137 ec12990_1337_1_126) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_471 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec12990_1337_1_473 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 978)) ec12990_1337_1_190) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_190 Bool.true (nat_lit 978) (ec12990_1337_1_472 e)

private theorem ec12990_1337_1_474 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_249 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_191 ec12990_1337_1_249) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_191 ec12990_1337_1_249 Bool.true Bool.false (ec12990_1337_1_473 e)

private theorem ec12990_1337_1_475 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1337_1_108 e) (ec12990_1337_1_48 e (ec12990_1337_1_84 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_140 ec12990_1337_1_209) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_395 e (ec12990_1337_1_433 e)

private theorem ec12990_1337_1_476 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1337_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec12990_1337_1_28 ec12990_1337_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_150 ec12990_1337_1_208) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_372 e (ec12990_1337_1_442 e)

private theorem ec12990_1337_1_477 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_150 ec12990_1337_1_208) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_476 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 200) (nat_lit 3) (nat_lit 2) (nat_lit 25) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec12990_1337_1_478 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_136 ec12990_1337_1_141) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_431 e (ec12990_1337_1_424 e)

private theorem ec12990_1337_1_479 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_140 ec12990_1337_1_209) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_475 e ((ec12990_1337_1_96 e).2.2.2.2.2.2.2.2.2.2.1 ((ec12990_1337_1_96 e).1 (ec12990_1337_1_146 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 804) ec12990_1337_1_23 (ec12990_1337_1_111 e) (Nat.add ec12990_1337_1_56 ec12990_1337_1_66) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1337_1_77 e) (nat_lit 0) (ec12990_1337_1_29 ec12990_1337_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec12990_1337_1_118 e)) (ec12990_1337_1_121 e ec12990_1337_1_3 (ec12990_1337_1_77 e) (ec12990_1337_1_57 e) (ec12990_1337_1_123 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_1337_1_118 e) ec12990_1337_1_56 ec12990_1337_1_66 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_1337_1_118 e) ec12990_1337_1_51 Bool.true (nat_lit 199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_1337_1_118 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1337_1_42 e) (nat_lit 0) ec12990_1337_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_1337_1_118 e)) (ec12990_1337_1_120 e (nat_lit 1) (ec12990_1337_1_42 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec12990_1337_1_205 e)) (ec12990_1337_1_155 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_1337_1_118 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec12990_1337_1_42 e)) (ec12990_1337_1_77 e) ec12990_1337_1_50 ec12990_1337_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_1337_1_118 e) (ec12990_1337_1_42 e) ec12990_1337_1_38 (nat_lit 200) (ec12990_1337_1_121 e (nat_lit 1) (ec12990_1337_1_42 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec12990_1337_1_205 e))) (ec12990_1337_1_120 e ec12990_1337_1_3 (ec12990_1337_1_77 e) (ec12990_1337_1_57 e) (ec12990_1337_1_123 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec12990_1337_1_77 e) (ec12990_1337_1_42 e) Bool.false (nat_lit 200) (nat_lit 0) (ec12990_1337_1_88 e)))))))

private theorem ec12990_1337_1_480 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec12990_1337_1_238) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_287 e ec12990_1337_1_238 Bool.false (nat_lit 12799) (ec12990_1337_1_477 e)

private theorem ec12990_1337_1_481 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec12990_1337_1_236) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_287 e ec12990_1337_1_236 Bool.false (nat_lit 12799) (ec12990_1337_1_479 e ec_h0)

private theorem ec12990_1337_1_482 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_233 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_237 ec12990_1337_1_233) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_291 e ec12990_1337_1_237 ec12990_1337_1_233 Bool.false Bool.false (ec12990_1337_1_481 e ec_h0)

private theorem ec12990_1337_1_483 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_221 ec12990_1337_1_207) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_427 e ec_h0 (ec12990_1337_1_447 e ec_h0)

private theorem ec12990_1337_1_484 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1337_1_84 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1337_1_52 e) ec12990_1337_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_143 ec12990_1337_1_197) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_390 e (ec12990_1337_1_456 e)

private theorem ec12990_1337_1_485 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_143 ec12990_1337_1_197) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_484 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec12990_1337_1_77 e) (ec12990_1337_1_42 e) Bool.false (nat_lit 200) (nat_lit 1) (ec12990_1337_1_88 e) ((by decide +kernel))).1 (ec12990_1337_1_155 e ec_h0))

private theorem ec12990_1337_1_486 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec12990_1337_1_230) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_287 e ec12990_1337_1_230 Bool.false (nat_lit 12799) (ec12990_1337_1_485 e ec_h0)

private theorem ec12990_1337_1_487 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_216 ec12990_1337_1_206) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_439 e (ec12990_1337_1_455 e)

private theorem ec12990_1337_1_488 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_201 ec12990_1337_1_211) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_458 e (ec12990_1337_1_440 e)

private theorem ec12990_1337_1_489 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_194 ec12990_1337_1_255) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_466 e (ec12990_1337_1_441 e)

private theorem ec12990_1337_1_490 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_218 ec12990_1337_1_192) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_430 e ec_h0 (ec12990_1337_1_478 e)

private theorem ec12990_1337_1_491 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_266 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_264 ec12990_1337_1_266) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_264 ec12990_1337_1_266 Bool.false Bool.false (ec12990_1337_1_489 e)

private theorem ec12990_1337_1_492 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_258 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_248 ec12990_1337_1_258) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_291 e ec12990_1337_1_248 ec12990_1337_1_258 Bool.true Bool.true (ec12990_1337_1_490 e ec_h0)

private theorem ec12990_1337_1_493 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_215 ec12990_1337_1_239) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_432 e (ec12990_1337_1_480 e)

private theorem ec12990_1337_1_494 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_220 ec12990_1337_1_252) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_425 e ec_h0 (ec12990_1337_1_483 e ec_h0)

private theorem ec12990_1337_1_495 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_232 ec12990_1337_1_256) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_329 e (ec12990_1337_1_493 e)

private theorem ec12990_1337_1_496 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_198 ec12990_1337_1_251) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_462 e (ec12990_1337_1_487 e)

private theorem ec12990_1337_1_497 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_263 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_260 ec12990_1337_1_263) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_291 e ec12990_1337_1_260 ec12990_1337_1_263 Bool.false Bool.false (ec12990_1337_1_496 e)

private theorem ec12990_1337_1_498 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_237 ec12990_1337_1_233) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_482 e ec_h0 (ec12990_1337_1_486 e ec_h0)

private theorem ec12990_1337_1_499 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_191 ec12990_1337_1_249) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_474 e (ec12990_1337_1_488 e)

private theorem ec12990_1337_1_500 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_242 ec12990_1337_1_257) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_470 e (ec12990_1337_1_498 e ec_h0)

private theorem ec12990_1337_1_501 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_271 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_269 ec12990_1337_1_271) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_291 e ec12990_1337_1_269 ec12990_1337_1_271 Bool.true Bool.true (ec12990_1337_1_500 e ec_h0)

private theorem ec12990_1337_1_502 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_264 ec12990_1337_1_266) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_491 e (ec12990_1337_1_495 e)

private theorem ec12990_1337_1_503 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_260 ec12990_1337_1_263) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_497 e (ec12990_1337_1_494 e ec_h0)

private theorem ec12990_1337_1_504 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_297 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_275 ec12990_1337_1_297) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_291 e ec12990_1337_1_275 ec12990_1337_1_297 Bool.false Bool.true (ec12990_1337_1_503 e ec_h0)

private theorem ec12990_1337_1_505 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_248 ec12990_1337_1_258) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_492 e ec_h0 (ec12990_1337_1_499 e)

private theorem ec12990_1337_1_506 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_279 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_270 ec12990_1337_1_279) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_291 e ec12990_1337_1_270 ec12990_1337_1_279 Bool.true Bool.false (ec12990_1337_1_505 e ec_h0)

private theorem ec12990_1337_1_507 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_270 ec12990_1337_1_279) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_506 e ec_h0 (ec12990_1337_1_502 e)

private theorem ec12990_1337_1_508 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) ec12990_1337_1_299 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_298 ec12990_1337_1_299) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1337_1_291 e ec12990_1337_1_298 ec12990_1337_1_299 Bool.true Bool.true (ec12990_1337_1_507 e ec_h0)

private theorem ec12990_1337_1_509 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec12990_1337_1_113 e) (ec12990_1337_1_99 e)) → @LT.lt Real Real.instLT (ec12990_1337_1_99 e) (ec12990_1337_1_113 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec12990_1337_1_113 e) (ec12990_1337_1_99 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec12990_1337_1_113 e) (ec12990_1337_1_99 e) h

private theorem ec12990_1337_1_510 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec12990_1337_1_113 e) (ec12990_1337_1_99 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec12990_1337_1_113 e) (ec12990_1337_1_99 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) (Nat.add ec12990_1337_1_298 ec12990_1337_1_299) (ec12990_1337_1_508 e ec_h0 (ec12990_1337_1_504 e ec_h0 (ec12990_1337_1_501 e ec_h0 (ec12990_1337_1_449 e ec_h0 (ec12990_1337_1_291 e ec12990_1337_1_247 ec12990_1337_1_225 Bool.false Bool.true (ec12990_1337_1_287 e ec12990_1337_1_246 Bool.false (nat_lit 12799) (ec12990_1337_1_403 e ((ec12990_1337_1_39 e (ec12990_1337_1_95 e)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1337_1_99 e) (ec12990_1337_1_113 e) ((ec12990_1337_1_94 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec12990_1337_1_27 e) ec12990_1337_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 5))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1337_1_9 e) (ec12990_1337_1_62 e ec_h0))) (ec12990_1337_1_509 e h))))) (ec12990_1337_1_287 e ec12990_1337_1_223 Bool.true (nat_lit 12799) (ec12990_1337_1_385 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec12990_1337_1_99 e) (ec12990_1337_1_113 e) (ec12990_1337_1_509 e h) (ec12990_1337_1_196 e ec_h0))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma demo_obstruction_oai {A : e.FullMat ℂ}
    {X : e.Points} (hx : Lattice e.ℓ X) {pick : e.Idle × e.SubSamples ↪ e.Sector}
    (ha : ∀ i j, Reads (rectified A)ᵀ Mon.val Mon.val Mon.val Mon.val
      (pick (i,j)) (X (e.front j)))
    (hd : CloseDown G 0 0 (e.setup.threshold e.quota) A) : False := by
  have small : e.ℓ ≤ e.quota / e.k := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec12990_1245_1_4 e) (ec12990_1245_1_80 e)) (ec12990_1245_1_215 e ec_h0)))
  have width : (e.k:ℝ) * e.deg ≤ e.quota := by
    exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec12990_1337_1_113 e) (ec12990_1337_1_99 e)) (ec12990_1337_1_510 e ec_h0)))
  exact hd.obstruction {
    y' := Mon.val
    y := Mon.val
    m' := Mon.val
    m := Mon.val
    states m hm := ⟨⟨m,hm.trans e.degree_lt_edge.le⟩,rfl⟩
    memory m hm := ⟨⟨m,hm.trans e.degree_lt_edge.le⟩,rfl⟩
    J := e.SubSamples
    pick := pick
    inj := pick.injective
    sample _ := X ∘ e.front
    action := ha
    solves _ := (hx.solves e.degree_lt_edge).mono (by
      
        exact (by rename_i ec_h0 ec_h1; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec12990_1786_1_709 e) (ec12990_1786_1_352 e)) (ec12990_1786_1_1937 e ec_h0))))
    size _ j l := ((hx.bound (e.front j)).mono small) l
    sufficient := e.quota_pos.le
    widths := ⟨e.deg,width,Mon.le,Mon.le⟩
    sectors := e.sectors_quota
    stateIn := e.Y_quota e.edge_le_deg
    stateOut := e.Y_quota le_rfl
    memIn := e.M_quota e.edge_le_deg
    memOut := e.M_quota le_rfl
  }

end Demo

/-! ## Amplification -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.demo_obstruction_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.demo_obstruction_oai
