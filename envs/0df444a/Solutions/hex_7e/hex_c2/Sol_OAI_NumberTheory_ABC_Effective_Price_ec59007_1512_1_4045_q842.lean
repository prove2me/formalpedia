-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4045_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:35:01.040881+00:00
-- url     : https://prove2.me/submissions/46445760-30c5-42c8-b963-38bc09ccb3e7

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_c9.hex_5f.Def_OAIQ842AE003
import Definitions.hex_71.hex_1e.Def_OAIQ842AE010
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_71.hex_8a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist_q842
import Theorems.hex_d2.hex_ed.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join_q842
import Theorems.hex_30.hex_b3.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left_q842
import Theorems.hex_57.hex_3a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge_q842
import Theorems.hex_04.hex_04.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right_q842
import Theorems.hex_0d.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_single_q842
import Theorems.hex_d3.hex_fa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeL_q842
import Theorems.hex_5a.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeR_q842
import Theorems.hex_fa.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_q842
import Theorems.hex_d0.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_1f.hex_24.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_q842
import Theorems.hex_c9.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_q842
import Theorems.hex_7b.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_q842
import Theorems.hex_e5.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_q842
import Theorems.hex_7a.hex_15.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_q842
import Theorems.hex_b3.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_q842
import Theorems.hex_65.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_q842
import Theorems.hex_5c.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_q842
import Theorems.hex_a4.hex_f8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_q842
import Theorems.hex_52.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_q842
import Theorems.hex_d2.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_q842
import Theorems.hex_af.hex_69.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_q842
import Theorems.hex_a4.hex_02.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Scl_Generate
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
-- module Solutions.OAIQ842AE.ABC_Effective_Price_Budget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Price
open ABC
open Real (log)

variable (p : Params)

private theorem ec59007_1512_1_21 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

private theorem ec59007_1512_1_32 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec59007_1512_1_49 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_32 p).2

private theorem ec59007_1512_1_50 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_32 p).1

private theorem ec59007_1512_1_55 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec59007_1512_1_63 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_49 p).2

private theorem ec59007_1512_1_65 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_49 p).1

private theorem ec59007_1512_1_69 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_63 p).1

private theorem ec59007_1512_1_154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_91 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LE.le Real Real.instLE (ec59007_1512_1_91 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_1512_1_91 p)

private theorem ec59007_1512_1_165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (ec59007_1512_1_103 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_1512_1_103 p)

private theorem ec59007_1512_1_344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1512_1_114)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1512_1_114)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1512_1_114) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1512_1_114 ((by decide +kernel))).2

private theorem ec59007_1512_1_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_72)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_72)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_72) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_55 p ec59007_1512_1_72 ((by decide +kernel))).2

private theorem ec59007_1512_1_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_96) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec59007_1512_1_91 p) ec59007_1512_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

private theorem ec59007_1512_1_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_114)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_114)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (ec59007_1512_1_103 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_114) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_165 p ec59007_1512_1_114 ((by decide +kernel))).2

private theorem ec59007_1512_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_115)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_115)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_91 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LE.le Real Real.instLE (ec59007_1512_1_91 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_115) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_154 p ec59007_1512_1_115 ((by decide +kernel))).2

private theorem ec59007_1512_1_509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1512_1_502 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1512_1_502 p))) (ec59007_1512_1_502 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_1512_1_502 p)

private theorem ec59007_1512_1_513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1512_1_501 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1512_1_501 p))) (ec59007_1512_1_501 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_1512_1_501 p)

private theorem ec59007_1512_1_514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1512_1_503 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec59007_1512_1_503 p)

private theorem ec59007_1512_1_524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1512_1_502 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_509 p).1

private theorem ec59007_1512_1_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1512_1_501 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_513 p).1

private theorem ec59007_1512_1_527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_500 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_500 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_500 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_500 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p))) (@LE.le Real Real.instLE (ec59007_1512_1_500 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec59007_1512_1_500 p)

private theorem ec59007_1512_1_585 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec59007_1512_1_468 ec59007_1512_1_75) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec59007_1512_1_75) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec59007_1512_1_75) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec59007_1512_1_468 ec59007_1512_1_75 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec59007_1512_1_680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_501 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_501 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_1512_1_501 p)).2.1 (ec59007_1512_1_386 p)

private theorem ec59007_1512_1_681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_502 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_502 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_1512_1_502 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec59007_1512_1_103 p) ec59007_1512_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1

private theorem ec59007_1512_1_689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1512_1_678 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_678 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec59007_1512_1_678 p)

private theorem ec59007_1512_1_774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_503 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_545 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_503 p) → @LT.lt Real Real.instLT (ec59007_1512_1_545 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_503 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_545 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_503 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_1512_1_545 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_503 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_545 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_503 p) → @LE.le Real Real.instLE (ec59007_1512_1_545 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1512_1_503 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_545 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1512_1_503 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_1512_1_545 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_503 p) → @LE.le Real Real.instLE (ec59007_1512_1_503 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_545 p) → @LE.le Real Real.instLE (ec59007_1512_1_545 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_503 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_545 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_503 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_545 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)

private theorem ec59007_1512_1_800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_515 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1512_1_515 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_50 p) (ec59007_1512_1_526 p)

private theorem ec59007_1512_1_801 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_515 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_526 p) (ec59007_1512_1_50 p)

private theorem ec59007_1512_1_831 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_521 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_91 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1512_1_521 p) (ec59007_1512_1_91 p) (ec59007_1512_1_21 p) (ec59007_1512_1_524 p)

private theorem ec59007_1512_1_863 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_113 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789

private theorem ec59007_1512_1_871 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_113 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789

private theorem ec59007_1512_1_873 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 ec59007_1512_1_113 ec59007_1512_1_789 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789

private theorem ec59007_1512_1_1429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1512_1_114) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_344 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_462 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec59007_1512_1_346 p).1 (ec59007_1512_1_801 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec59007_1512_1_462 p) (ec59007_1512_1_65 p)))

private theorem ec59007_1512_1_1535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_459 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_78 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1512_1_459 p) (ec59007_1512_1_78 p) (ec59007_1512_1_69 p) (ec59007_1512_1_1429 p)

private theorem ec59007_1512_1_1565 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 ec59007_1512_1_15 ec59007_1512_1_327 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 ec59007_1512_1_15 ec59007_1512_1_665 ec59007_1512_1_327 ec59007_1512_1_873

private theorem ec59007_1512_1_2199 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)

private theorem ec59007_1512_1_2200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) d_1 t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)

private theorem ec59007_1512_1_2202 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)

private theorem ec59007_1512_1_2203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)

private theorem ec59007_1512_1_2204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2207 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) ec59007_1512_1_133 ec59007_1512_1_840 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_1512_1_133) (Nat.mul n ec59007_1512_1_840) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2206 p d i ec59007_1512_1_133 ec59007_1512_1_840

private theorem ec59007_1512_1_2221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1512_1_934 p) (ec59007_1512_1_805 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec59007_1512_1_503 p) (ec59007_1512_1_678 p) (ec59007_1512_1_545 p) (ec59007_1512_1_934 p) (ec59007_1512_1_805 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_q842 (ec59007_1512_1_587 p (ec59007_1512_1_678 p)) (ec59007_1512_1_934 p) (ec59007_1512_1_1080 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec59007_1512_1_503 p) (ec59007_1512_1_678 p) (ec59007_1512_1_649 p) (ec59007_1512_1_778 p) (ec59007_1512_1_1080 p) (ec59007_1512_1_514 p) (ec59007_1512_1_689 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec59007_1512_1_503 p) ec59007_1512_1_133 (ec59007_1512_1_778 p) (ec59007_1512_1_778 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec59007_1512_1_778 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec59007_1512_1_678 p) (ec59007_1512_1_503 p) (ec59007_1512_1_778 p) (ec59007_1512_1_649 p) (ec59007_1512_1_1080 p) (ec59007_1512_1_689 p) (ec59007_1512_1_514 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec59007_1512_1_503 p) (ec59007_1512_1_778 p) ec59007_1512_1_133 (ec59007_1512_1_778 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_q842 (ec59007_1512_1_778 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_1512_1_805 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec59007_1512_1_678 p) (ec59007_1512_1_545 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec59007_1512_1_133 (ec59007_1512_1_545 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842))

private theorem ec59007_1512_1_2228 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_665 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 (Nat.add ec59007_1512_1_338 ec59007_1512_1_474) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_665 (nat_lit 0) (ec59007_1512_1_118 ec59007_1512_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_1512_1_864) (ec59007_1512_1_871 ec59007_1512_1_15 ec59007_1512_1_665 ec59007_1512_1_327 ec59007_1512_1_873) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_1512_1_864 ec59007_1512_1_338 ec59007_1512_1_474 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_1512_1_864 ec59007_1512_1_235 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_1512_1_864 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_133 (nat_lit 0) ec59007_1512_1_175 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_1512_1_864) (ec59007_1512_1_863 (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_1512_1_1565) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_1512_1_864 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec59007_1512_1_133) ec59007_1512_1_665 ec59007_1512_1_251 ec59007_1512_1_216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_1512_1_864 ec59007_1512_1_133 ec59007_1512_1_158 (nat_lit 10000000000) (ec59007_1512_1_871 (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_1512_1_1565)) (ec59007_1512_1_863 ec59007_1512_1_15 ec59007_1512_1_665 ec59007_1512_1_327 ec59007_1512_1_873) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec59007_1512_1_665 ec59007_1512_1_133 Bool.false (nat_lit 10000000000) (nat_lit 0) ec59007_1512_1_585)))

private theorem ec59007_1512_1_2248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_103 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_665 (ec59007_1512_1_103 p) ec59007_1512_1_2228 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec59007_1512_1_2250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_934 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_805 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_1512_1_934 p) (ec59007_1512_1_805 p) (ec59007_1512_1_2221 p)

private theorem ec59007_1512_1_2280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_774 p).1 ((ec59007_1512_1_420 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_521 p) (ec59007_1512_1_91 p) (ec59007_1512_1_524 p) (ec59007_1512_1_21 p))) ((ec59007_1512_1_527 p).2.1 ((ec59007_1512_1_419 p).1 (ec59007_1512_1_2248 p)))

private theorem ec59007_1512_1_2284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_503 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_545 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_774 p).2.2.2.2.2.2.2.2.2.2.1 (ec59007_1512_1_2280 p)

private theorem ec59007_1512_1_2372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_797 (ec59007_1512_1_2186 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_797 (ec59007_1512_1_163 p) (ec59007_1512_1_2186 p d i) (ec59007_1512_1_2199 p d i)

private theorem ec59007_1512_1_2387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_776 (ec59007_1512_1_2175 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_776 (ec59007_1512_1_531 p) (ec59007_1512_1_2175 p d i) (ec59007_1512_1_2372 p d i)

private theorem ec59007_1512_1_2390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_767 (ec59007_1512_1_2171 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_767 (ec59007_1512_1_155 p) (ec59007_1512_1_2171 p d i) (ec59007_1512_1_2387 p d i)

private theorem ec59007_1512_1_2405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (ec59007_1512_1_607 p) ec59007_1512_1_1485 → @LT.lt Real Real.instLT (ec59007_1512_1_562 p) (ec59007_1512_1_607 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1330 ec59007_1512_1_1485) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2204 p d i (ec59007_1512_1_562 p) (ec59007_1512_1_607 p) ec59007_1512_1_1330 ec59007_1512_1_1485 (ec59007_1512_1_2207 p d i (ec59007_1512_1_531 p) ec59007_1512_1_1302 (nat_lit 65536) (ec59007_1512_1_2203 p d i ec59007_1512_1_776 (ec59007_1512_1_531 p) (ec59007_1512_1_2175 p d i) (ec59007_1512_1_2372 p d i)))

private theorem ec59007_1512_1_2425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_761 (ec59007_1512_1_2161 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_761 (ec59007_1512_1_529 p) (ec59007_1512_1_2161 p d i) (ec59007_1512_1_2390 p d i)

private theorem ec59007_1512_1_2427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_529 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 ec59007_1512_1_761) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2203 p d i ec59007_1512_1_761 (ec59007_1512_1_529 p) (ec59007_1512_1_2161 p d i) (ec59007_1512_1_2390 p d i)

private theorem ec59007_1512_1_2446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1512_1_529 p))) (Nat.mul (nat_lit 65536) ec59007_1512_1_1262) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2207 p d i (ec59007_1512_1_529 p) ec59007_1512_1_1262 (nat_lit 65536) (ec59007_1512_1_2427 p d i)

private theorem ec59007_1512_1_2458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_753 (ec59007_1512_1_2149 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_753 (ec59007_1512_1_83 p) (ec59007_1512_1_2149 p d i) (ec59007_1512_1_2425 p d i)

private theorem ec59007_1512_1_2466 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (ec59007_1512_1_608 p) ec59007_1512_1_1471 → @LT.lt Real Real.instLT (ec59007_1512_1_557 p) (ec59007_1512_1_608 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1297 ec59007_1512_1_1471) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2204 p d i (ec59007_1512_1_557 p) (ec59007_1512_1_608 p) ec59007_1512_1_1297 ec59007_1512_1_1471 (ec59007_1512_1_2446 p d i)

private theorem ec59007_1512_1_2493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_733 (ec59007_1512_1_2140 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_733 (ec59007_1512_1_490 p) (ec59007_1512_1_2140 p d i) (ec59007_1512_1_2458 p d i)

private theorem ec59007_1512_1_2518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_703 (ec59007_1512_1_2135 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_703 (ec59007_1512_1_161 p) (ec59007_1512_1_2135 p d i) (ec59007_1512_1_2493 p d i)

private theorem ec59007_1512_1_2551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_686 (ec59007_1512_1_2121 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_686 (ec59007_1512_1_627 p) (ec59007_1512_1_2121 p d i) (ec59007_1512_1_2518 p d i)

private theorem ec59007_1512_1_2582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_669 (ec59007_1512_1_2110 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_669 (ec59007_1512_1_484 p) (ec59007_1512_1_2110 p d i) (ec59007_1512_1_2551 p d i)

private theorem ec59007_1512_1_2597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_650 (ec59007_1512_1_2098 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_650 (ec59007_1512_1_176 p) (ec59007_1512_1_2098 p d i) (ec59007_1512_1_2582 p d i)

private theorem ec59007_1512_1_2598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (ec59007_1512_1_176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 ec59007_1512_1_650) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i ec59007_1512_1_650 (ec59007_1512_1_176 p) (ec59007_1512_1_2098 p d i) (ec59007_1512_1_2582 p d i)

private theorem ec59007_1512_1_2623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (ec59007_1512_1_946 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 ec59007_1512_1_624) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i ec59007_1512_1_624 (ec59007_1512_1_946 p) (ec59007_1512_1_2082 p d i) (ec59007_1512_1_2597 p d i)

private theorem ec59007_1512_1_2624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_624 (ec59007_1512_1_2082 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_624 (ec59007_1512_1_946 p) (ec59007_1512_1_2082 p d i) (ec59007_1512_1_2597 p d i)

private theorem ec59007_1512_1_2642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_615 (ec59007_1512_1_2058 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_615 (ec59007_1512_1_1076 p) (ec59007_1512_1_2058 p d i) (ec59007_1512_1_2624 p d i)

private theorem ec59007_1512_1_2663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_493 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 ec59007_1512_1_595) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2203 p d i ec59007_1512_1_595 (ec59007_1512_1_493 p) (ec59007_1512_1_2037 p d i) (ec59007_1512_1_2642 p d i)

private theorem ec59007_1512_1_2664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_595 (ec59007_1512_1_2037 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_595 (ec59007_1512_1_493 p) (ec59007_1512_1_2037 p d i) (ec59007_1512_1_2642 p d i)

private theorem ec59007_1512_1_2682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (ec59007_1512_1_176 p) ec59007_1512_1_1164 → @LE.le Real Real.instLE (ec59007_1512_1_493 p) (ec59007_1512_1_176 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1121 ec59007_1512_1_1164) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2213 p d i (ec59007_1512_1_493 p) (ec59007_1512_1_176 p) ec59007_1512_1_1121 ec59007_1512_1_1164 (ec59007_1512_1_2663 p d i)

private theorem ec59007_1512_1_2684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (ec59007_1512_1_59 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 ec59007_1512_1_571) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i ec59007_1512_1_571 (ec59007_1512_1_59 p) (ec59007_1512_1_2015 p d i) (ec59007_1512_1_2664 p d i)

private theorem ec59007_1512_1_2685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_571 (ec59007_1512_1_2015 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_571 (ec59007_1512_1_59 p) (ec59007_1512_1_2015 p d i) (ec59007_1512_1_2664 p d i)

private theorem ec59007_1512_1_2706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_535 (ec59007_1512_1_1992 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_535 (ec59007_1512_1_501 p) (ec59007_1512_1_1992 p d i) (ec59007_1512_1_2685 p d i)

private theorem ec59007_1512_1_2707 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (ec59007_1512_1_501 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 ec59007_1512_1_535) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i ec59007_1512_1_535 (ec59007_1512_1_501 p) (ec59007_1512_1_1992 p d i) (ec59007_1512_1_2685 p d i)

private theorem ec59007_1512_1_2728 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) ec59007_1512_1_190 ec59007_1512_1_868 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_501 p) ec59007_1512_1_190) (Nat.add ec59007_1512_1_1088 ec59007_1512_1_868) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2205 p d i (ec59007_1512_1_501 p) ec59007_1512_1_190 ec59007_1512_1_1088 ec59007_1512_1_868 (ec59007_1512_1_2707 p d i)

private theorem ec59007_1512_1_2733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_504 (ec59007_1512_1_1977 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_504 (ec59007_1512_1_99 p i) (ec59007_1512_1_1977 p d) (ec59007_1512_1_2706 p d i)

private theorem ec59007_1512_1_2744 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_543 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 ec59007_1512_1_489) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2203 p d i ec59007_1512_1_489 (ec59007_1512_1_543 p) (ec59007_1512_1_1946 p d) (ec59007_1512_1_2733 p d i)

private theorem ec59007_1512_1_2745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_489 (ec59007_1512_1_1946 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_489 (ec59007_1512_1_543 p) (ec59007_1512_1_1946 p d) (ec59007_1512_1_2733 p d i)

private theorem ec59007_1512_1_2763 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (ec59007_1512_1_59 p) ec59007_1512_1_1105 → @LE.le Real Real.instLE (ec59007_1512_1_543 p) (ec59007_1512_1_59 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1048 ec59007_1512_1_1105) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2213 p d i (ec59007_1512_1_543 p) (ec59007_1512_1_59 p) ec59007_1512_1_1048 ec59007_1512_1_1105 (ec59007_1512_1_2744 p d i)

private theorem ec59007_1512_1_2766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (ec59007_1512_1_502 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 ec59007_1512_1_465) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i ec59007_1512_1_465 (ec59007_1512_1_502 p) (ec59007_1512_1_1917 p d) (ec59007_1512_1_2745 p d i)

private theorem ec59007_1512_1_2767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_465 (ec59007_1512_1_1917 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_465 (ec59007_1512_1_502 p) (ec59007_1512_1_1917 p d) (ec59007_1512_1_2745 p d i)

private theorem ec59007_1512_1_2783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) ec59007_1512_1_190 ec59007_1512_1_868 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_502 p) ec59007_1512_1_190) (Nat.add ec59007_1512_1_1031 ec59007_1512_1_868) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2205 p d i (ec59007_1512_1_502 p) ec59007_1512_1_190 ec59007_1512_1_1031 ec59007_1512_1_868 (ec59007_1512_1_2766 p d i)

private theorem ec59007_1512_1_2785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_434 (ec59007_1512_1_1859 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_434 (ec59007_1512_1_547 p) (ec59007_1512_1_1859 p d) (ec59007_1512_1_2767 p d i)

private theorem ec59007_1512_1_2787 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_547 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 ec59007_1512_1_434) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2203 p d i ec59007_1512_1_434 (ec59007_1512_1_547 p) (ec59007_1512_1_1859 p d) (ec59007_1512_1_2767 p d i)

private theorem ec59007_1512_1_2802 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (ec59007_1512_1_163 p) ec59007_1512_1_1327 → @LE.le Real Real.instLE (ec59007_1512_1_547 p) (ec59007_1512_1_163 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1000 ec59007_1512_1_1327) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2213 p d i (ec59007_1512_1_547 p) (ec59007_1512_1_163 p) ec59007_1512_1_1000 ec59007_1512_1_1327 (ec59007_1512_1_2787 p d i)

private theorem ec59007_1512_1_2803 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (ec59007_1512_1_822 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 ec59007_1512_1_397) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i ec59007_1512_1_397 (ec59007_1512_1_822 p) (ec59007_1512_1_1648 p d) (ec59007_1512_1_2785 p d i)

private theorem ec59007_1512_1_2804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_397 (ec59007_1512_1_1648 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_397 (ec59007_1512_1_822 p) (ec59007_1512_1_1648 p d) (ec59007_1512_1_2785 p d i)

private theorem ec59007_1512_1_2805 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_822 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 ec59007_1512_1_397) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2203 p d i ec59007_1512_1_397 (ec59007_1512_1_822 p) (ec59007_1512_1_1648 p d) (ec59007_1512_1_2785 p d i)

private theorem ec59007_1512_1_2824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_351 (ec59007_1512_1_1569 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_351 (ec59007_1512_1_185 d) (ec59007_1512_1_1569 p d) (ec59007_1512_1_2804 p d i)

private theorem ec59007_1512_1_2826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (ec59007_1512_1_946 p) ec59007_1512_1_1143 → @Eq Real (ec59007_1512_1_946 p) (ec59007_1512_1_822 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_990 ec59007_1512_1_1143) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2209 p d i (ec59007_1512_1_822 p) (ec59007_1512_1_946 p) ec59007_1512_1_990 ec59007_1512_1_1143 (ec59007_1512_1_2805 p d i)

private theorem ec59007_1512_1_2838 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_312 (ec59007_1512_1_1482 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_312 (ec59007_1512_1_453 p d) (ec59007_1512_1_1482 p) (ec59007_1512_1_2824 p d i)

private theorem ec59007_1512_1_2856 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_547 p) (ec59007_1512_1_163 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1000 ec59007_1512_1_1327) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2802 p d i (ec59007_1512_1_2202 p d i ec59007_1512_1_797 (ec59007_1512_1_163 p) (ec59007_1512_1_2186 p d i) (ec59007_1512_1_2199 p d i))

private theorem ec59007_1512_1_2857 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1000 ec59007_1512_1_1327) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2856 p d i (ec59007_1512_1_831 p)

private theorem ec59007_1512_1_2866 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_217 (ec59007_1512_1_1270 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_217 (ec59007_1512_1_533 p) (ec59007_1512_1_1270 p) (ec59007_1512_1_2838 p d i)

private theorem ec59007_1512_1_2875 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ (nat_lit 2985002270759321599)) ec59007_1512_1_1608) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2212 p d i ec59007_1512_1_1608 Bool.false (nat_lit 2985002270759321599) (ec59007_1512_1_2857 p d i)

private theorem ec59007_1512_1_2885 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_574 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 ec59007_1512_1_159) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2203 p d i ec59007_1512_1_159 (ec59007_1512_1_574 p) (ec59007_1512_1_945 p) (ec59007_1512_1_2866 p d i)

private theorem ec59007_1512_1_2886 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_159 (ec59007_1512_1_945 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_159 (ec59007_1512_1_574 p) (ec59007_1512_1_945 p) (ec59007_1512_1_2866 p d i)

private theorem ec59007_1512_1_2904 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) ec59007_1512_1_1558 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1619 ec59007_1512_1_1558) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2211 p d i ec59007_1512_1_1619 ec59007_1512_1_1558 Bool.false Bool.false (ec59007_1512_1_2875 p d i)

private theorem ec59007_1512_1_2910 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_79 (ec59007_1512_1_701 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_79 ec59007_1512_1_488 (ec59007_1512_1_701 p) (ec59007_1512_1_2886 p d i)

private theorem ec59007_1512_1_2929 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_7 ec59007_1512_1_294 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_7 (ec59007_1512_1_532 p) ec59007_1512_1_294 (ec59007_1512_1_2910 p d i)

private theorem ec59007_1512_1_2931 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_532 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 ec59007_1512_1_7) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2203 p d i ec59007_1512_1_7 (ec59007_1512_1_532 p) ec59007_1512_1_294 (ec59007_1512_1_2910 p d i)

private theorem ec59007_1512_1_2952 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) ec59007_1512_1_133 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 220254291792556280439161536971628871680)) (ec59007_1512_1_2929 p d i)

private theorem ec59007_1512_1_2954 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_574 p)) ec59007_1512_1_910 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_532 p) (ec59007_1512_1_574 p))) (Nat.add ec59007_1512_1_870 ec59007_1512_1_910) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2208 p d i (ec59007_1512_1_532 p) (ec59007_1512_1_574 p) ec59007_1512_1_870 ec59007_1512_1_910 (ec59007_1512_1_2931 p d i)

private theorem ec59007_1512_1_2982 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec59007_1512_1_133) (Nat.mul (nat_lit 1048576) ec59007_1512_1_840) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2220 p d i (nat_lit 1048576) (ec59007_1512_1_2952 p d i)

private theorem ec59007_1512_1_3027 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_493 p) (ec59007_1512_1_176 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1121 ec59007_1512_1_1164) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2682 p d i (ec59007_1512_1_2598 p d i)

private theorem ec59007_1512_1_3028 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1121 ec59007_1512_1_1164) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3027 p d i (ec59007_1512_1_1535 p)

private theorem ec59007_1512_1_3060 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1587) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2212 p d i ec59007_1512_1_1587 Bool.false (nat_lit 6553599) (ec59007_1512_1_3028 p d i)

private theorem ec59007_1512_1_3225 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_946 p) (ec59007_1512_1_822 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_990 ec59007_1512_1_1143) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2826 p d i (ec59007_1512_1_2623 p d i)

private theorem ec59007_1512_1_3231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_543 p) (ec59007_1512_1_59 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1048 ec59007_1512_1_1105) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2763 p d i (ec59007_1512_1_2684 p d i)

private theorem ec59007_1512_1_3232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1048 ec59007_1512_1_1105) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3231 p d i (ec59007_1512_1_800 p)

private theorem ec59007_1512_1_3246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_990 ec59007_1512_1_1143) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3225 p d i (ec59007_1512_1_2250 p)

private theorem ec59007_1512_1_3250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ (nat_lit 4554751999)) ec59007_1512_1_1541) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2212 p d i ec59007_1512_1_1541 Bool.false (nat_lit 4554751999) (ec59007_1512_1_3232 p d i)

private theorem ec59007_1512_1_3266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1543) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2212 p d i ec59007_1512_1_1543 Bool.false (nat_lit 6553599) (ec59007_1512_1_3246 p d i)

private theorem ec59007_1512_1_3290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) ec59007_1512_1_1942 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1556 ec59007_1512_1_1942) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2211 p d i ec59007_1512_1_1556 ec59007_1512_1_1942 Bool.false Bool.false (ec59007_1512_1_3266 p d i)

private theorem ec59007_1512_1_3477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_501 p) ec59007_1512_1_190) (Nat.add ec59007_1512_1_1088 ec59007_1512_1_868) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2728 p d i (ec59007_1512_1_2982 p d i)

private theorem ec59007_1512_1_3530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_502 p) ec59007_1512_1_190) (Nat.add ec59007_1512_1_1031 ec59007_1512_1_868) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2783 p d i (ec59007_1512_1_2982 p d i)

private theorem ec59007_1512_1_3583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT (ec59007_1512_1_562 p) (ec59007_1512_1_607 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1330 ec59007_1512_1_1485) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2405 p d i (ec59007_1512_1_3477 p d i)

private theorem ec59007_1512_1_3585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1330 ec59007_1512_1_1485) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3583 p d i (ec59007_1512_1_680 p)

private theorem ec59007_1512_1_3596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ (nat_lit 4554751999)) ec59007_1512_1_1845) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2212 p d i ec59007_1512_1_1845 Bool.true (nat_lit 4554751999) (ec59007_1512_1_3585 p d i)

private theorem ec59007_1512_1_3597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_532 p) (ec59007_1512_1_574 p))) (Nat.add ec59007_1512_1_870 ec59007_1512_1_910) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2954 p d i (ec59007_1512_1_2885 p d i)

private theorem ec59007_1512_1_3605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (ec59007_1512_1_822 p) ec59007_1512_1_994 → @Eq Real (ec59007_1512_1_822 p) (ec59007_1512_1_787 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1410 ec59007_1512_1_994) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2209 p d i (ec59007_1512_1_787 p) (ec59007_1512_1_822 p) ec59007_1512_1_1410 ec59007_1512_1_994 (ec59007_1512_1_3597 p d i)

private theorem ec59007_1512_1_3644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT (ec59007_1512_1_557 p) (ec59007_1512_1_608 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1297 ec59007_1512_1_1471) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2466 p d i (ec59007_1512_1_3530 p d i)

private theorem ec59007_1512_1_3647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1297 ec59007_1512_1_1471) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3644 p d i (ec59007_1512_1_681 p)

private theorem ec59007_1512_1_3655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) ec59007_1512_1_1849 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1829 ec59007_1512_1_1849) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2211 p d i ec59007_1512_1_1829 ec59007_1512_1_1849 Bool.true Bool.true (ec59007_1512_1_3647 p d i)

private theorem ec59007_1512_1_3717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1619 ec59007_1512_1_1558) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2904 p d i (ec59007_1512_1_3250 p d i)

private theorem ec59007_1512_1_3785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_822 p) (ec59007_1512_1_787 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1410 ec59007_1512_1_994) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3605 p d i (ec59007_1512_1_2803 p d i)

private theorem ec59007_1512_1_3787 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1410 ec59007_1512_1_994) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3785 p d i (ec59007_1512_1_2284 p)

private theorem ec59007_1512_1_3789 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1654) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2212 p d i ec59007_1512_1_1654 Bool.false (nat_lit 6553599) (ec59007_1512_1_3787 p d i)

private theorem ec59007_1512_1_3790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) ec59007_1512_1_1596 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1671 ec59007_1512_1_1596) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2211 p d i ec59007_1512_1_1671 ec59007_1512_1_1596 Bool.false Bool.false (ec59007_1512_1_3789 p d i)

private theorem ec59007_1512_1_3908 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1556 ec59007_1512_1_1942) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3290 p d i (ec59007_1512_1_3717 p d i)

private theorem ec59007_1512_1_3911 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) ec59007_1512_1_2118 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_2039 ec59007_1512_1_2118) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2211 p d i ec59007_1512_1_2039 ec59007_1512_1_2118 Bool.false Bool.true (ec59007_1512_1_3908 p d i)

private theorem ec59007_1512_1_3920 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1671 ec59007_1512_1_1596) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3790 p d i (ec59007_1512_1_3060 p d i)

private theorem ec59007_1512_1_3923 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1829 ec59007_1512_1_1849) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3655 p d i (ec59007_1512_1_3596 p d i)

private theorem ec59007_1512_1_3926 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) ec59007_1512_1_1961 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_2026 ec59007_1512_1_1961) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2211 p d i ec59007_1512_1_2026 ec59007_1512_1_1961 Bool.true Bool.false (ec59007_1512_1_3923 p d i)

private theorem ec59007_1512_1_4015 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_2026 ec59007_1512_1_1961) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3926 p d i (ec59007_1512_1_3920 p d i)

private theorem ec59007_1512_1_4044 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_2039 ec59007_1512_1_2118) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3911 p d i (ec59007_1512_1_4015 p d i)

private theorem ec59007_1512_1_4045_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) ec59007_1512_1_2223 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_2191 ec59007_1512_1_2223) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2211 p d i ec59007_1512_1_2191 ec59007_1512_1_2223 Bool.true Bool.true (ec59007_1512_1_4044 p d i)

open OAI.NumberTheory.Transcendence.Tensor

end OAI.NumberTheory.ABC.Effective.Price
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4045_q842_oai := @OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4045_q842_oai
