-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4073_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:35:17.225079+00:00
-- url     : https://prove2.me/submissions/52636a8c-755f-4aef-868e-e4480063f132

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
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_c9.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_q842
import Theorems.hex_7b.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_q842
import Theorems.hex_38.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_negM_q842
import Theorems.hex_e5.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_q842
import Theorems.hex_fc.hex_ff.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_q842
import Theorems.hex_b3.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_q842
import Theorems.hex_65.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_q842
import Theorems.hex_5c.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_q842
import Theorems.hex_a4.hex_f8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_q842
import Theorems.hex_52.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_q842
import Theorems.hex_d2.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842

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

private theorem ec59007_1512_1_32 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec59007_1512_1_49 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_32 p).2

private theorem ec59007_1512_1_55 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec59007_1512_1_63 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_49 p).2

private theorem ec59007_1512_1_65 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_49 p).1

private theorem ec59007_1512_1_116 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_63 p).2.2.1

private theorem ec59007_1512_1_154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_91 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LE.le Real Real.instLE (ec59007_1512_1_91 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_1512_1_91 p)

private theorem ec59007_1512_1_165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (ec59007_1512_1_103 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_1512_1_103 p)

private theorem ec59007_1512_1_343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_55 p ec59007_1512_1_100 ((by decide +kernel))

private theorem ec59007_1512_1_344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1512_1_114)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1512_1_114)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1512_1_114) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1512_1_114 ((by decide +kernel))).2

private theorem ec59007_1512_1_345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_343 p).2

private theorem ec59007_1512_1_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_72)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_72)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_72) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_55 p ec59007_1512_1_72 ((by decide +kernel))).2

private theorem ec59007_1512_1_387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_345 p).2.1

private theorem ec59007_1512_1_389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_72)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_346 p).2.1

private theorem ec59007_1512_1_390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_102)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_55 p ec59007_1512_1_102 ((by decide +kernel))).2.2.1

private theorem ec59007_1512_1_391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1512_1_114)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_344 p).2.1

private theorem ec59007_1512_1_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_114)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_114)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (ec59007_1512_1_103 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_114) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_165 p ec59007_1512_1_114 ((by decide +kernel))).2

private theorem ec59007_1512_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_115)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_115)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_91 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LE.le Real Real.instLE (ec59007_1512_1_91 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_115) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_154 p ec59007_1512_1_115 ((by decide +kernel))).2

private theorem ec59007_1512_1_421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_102)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_102)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (ec59007_1512_1_103 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_102) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_165 p ec59007_1512_1_102 ((by decide +kernel))).2

private theorem ec59007_1512_1_426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_115)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_91 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_420 p).2.1

private theorem ec59007_1512_1_427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_114)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_419 p).2.1

private theorem ec59007_1512_1_428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_96)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_91 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_154 p ec59007_1512_1_96 ((by decide +kernel))).2.2.1

private theorem ec59007_1512_1_429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_102)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_421 p).2.1

private theorem ec59007_1512_1_509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1512_1_502 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1512_1_502 p))) (ec59007_1512_1_502 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_1512_1_502 p)

private theorem ec59007_1512_1_513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1512_1_501 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1512_1_501 p))) (ec59007_1512_1_501 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_1512_1_501 p)

private theorem ec59007_1512_1_514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1512_1_503 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec59007_1512_1_503 p)

private theorem ec59007_1512_1_523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1512_1_501 p))) (ec59007_1512_1_501 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_513 p).2

private theorem ec59007_1512_1_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1512_1_502 p))) (ec59007_1512_1_502 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_509 p).2

private theorem ec59007_1512_1_527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_500 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_500 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_500 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_500 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p))) (@LE.le Real Real.instLE (ec59007_1512_1_500 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec59007_1512_1_500 p)

private theorem ec59007_1512_1_534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_500 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_527 p).1

private theorem ec59007_1512_1_575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_462 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) (ec59007_1512_1_462 p) (ec59007_1512_1_65 p)

private theorem ec59007_1512_1_689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1512_1_678 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_678 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec59007_1512_1_678 p)

private theorem ec59007_1512_1_1155 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_85 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_1062 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_1512_1_85 p) (ec59007_1512_1_1062 p) (ec59007_1512_1_116 p)

private theorem ec59007_1512_1_2221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1512_1_934 p) (ec59007_1512_1_805 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec59007_1512_1_503 p) (ec59007_1512_1_678 p) (ec59007_1512_1_545 p) (ec59007_1512_1_934 p) (ec59007_1512_1_805 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_q842 (ec59007_1512_1_587 p (ec59007_1512_1_678 p)) (ec59007_1512_1_934 p) (ec59007_1512_1_1080 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec59007_1512_1_503 p) (ec59007_1512_1_678 p) (ec59007_1512_1_649 p) (ec59007_1512_1_778 p) (ec59007_1512_1_1080 p) (ec59007_1512_1_514 p) (ec59007_1512_1_689 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec59007_1512_1_503 p) ec59007_1512_1_133 (ec59007_1512_1_778 p) (ec59007_1512_1_778 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec59007_1512_1_778 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec59007_1512_1_678 p) (ec59007_1512_1_503 p) (ec59007_1512_1_778 p) (ec59007_1512_1_649 p) (ec59007_1512_1_1080 p) (ec59007_1512_1_689 p) (ec59007_1512_1_514 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec59007_1512_1_503 p) (ec59007_1512_1_778 p) ec59007_1512_1_133 (ec59007_1512_1_778 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_q842 (ec59007_1512_1_778 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_1512_1_805 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec59007_1512_1_678 p) (ec59007_1512_1_545 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec59007_1512_1_133 (ec59007_1512_1_545 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842))

private theorem ec59007_1512_1_2250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_934 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_805 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_1512_1_934 p) (ec59007_1512_1_805 p) (ec59007_1512_1_2221 p)

private theorem ec59007_1512_1_2325 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) d_1 t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)

private theorem ec59007_1512_1_2326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)

private theorem ec59007_1512_1_2328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)

private theorem ec59007_1512_1_2329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856470963480) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856470963480) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856470963480) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_936 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)

private theorem ec59007_1512_1_2330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1512_1_2327 p r c d i)

private theorem ec59007_1512_1_2331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1512_1_2327 p r c d i)

private theorem ec59007_1512_1_2332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_2327 p r c d i)

private theorem ec59007_1512_1_2333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1512_1_2327 p r c d i)

private theorem ec59007_1512_1_2334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_2327 p r c d i)

private theorem ec59007_1512_1_2336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1512_1_2327 p r c d i)

private theorem ec59007_1512_1_2339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_2327 p r c d i)

private theorem ec59007_1512_1_2346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) ec59007_1512_1_133 ec59007_1512_1_972 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_1512_1_133) (Nat.mul n ec59007_1512_1_972) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2333 p r c d i ec59007_1512_1_133 ec59007_1512_1_972

private theorem ec59007_1512_1_2350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_59 p)) ec59007_1512_1_1240 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec59007_1512_1_59 p))) (Nat.mul n ec59007_1512_1_1240) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2336 p r c d i (ec59007_1512_1_59 p) ec59007_1512_1_1240

private theorem ec59007_1512_1_2352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_163 p)) ec59007_1512_1_1458 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec59007_1512_1_163 p))) (Nat.mul n ec59007_1512_1_1458) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2336 p r c d i (ec59007_1512_1_163 p) ec59007_1512_1_1458

private theorem ec59007_1512_1_2385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_922 (ec59007_1512_1_2288 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_922 (ec59007_1512_1_163 p) (ec59007_1512_1_2288 p r c d i) (ec59007_1512_1_2328 p r c d i)

private theorem ec59007_1512_1_2386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_163 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_936 ec59007_1512_1_922) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2329 p r c d i ec59007_1512_1_922 (ec59007_1512_1_163 p) (ec59007_1512_1_2288 p r c d i) (ec59007_1512_1_2328 p r c d i)

private theorem ec59007_1512_1_2395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_531 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_895) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_895 (ec59007_1512_1_531 p) (ec59007_1512_1_2283 p r c d i) (ec59007_1512_1_2385 p r c d i)

private theorem ec59007_1512_1_2396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_895 (ec59007_1512_1_2283 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_895 (ec59007_1512_1_531 p) (ec59007_1512_1_2283 p r c d i) (ec59007_1512_1_2385 p r c d i)

private theorem ec59007_1512_1_2407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_532 p) ec59007_1512_1_996 → @Eq Real (ec59007_1512_1_532 p) (ec59007_1512_1_214 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1469 ec59007_1512_1_996) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2330 p r c d i (ec59007_1512_1_214 p) (ec59007_1512_1_532 p) ec59007_1512_1_1469 ec59007_1512_1_996 (ec59007_1512_1_2352 p r c d i (nat_lit 6) (ec59007_1512_1_2386 p r c d i))

private theorem ec59007_1512_1_2408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_531 p) ec59007_1512_1_1451 → @Eq Real (ec59007_1512_1_531 p) (ec59007_1512_1_263 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1473 ec59007_1512_1_1451) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2330 p r c d i (ec59007_1512_1_263 p) (ec59007_1512_1_531 p) ec59007_1512_1_1473 ec59007_1512_1_1451 (ec59007_1512_1_2352 p r c d i (nat_lit 10000) (ec59007_1512_1_2386 p r c d i))

private theorem ec59007_1512_1_2443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_155 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_887) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_887 (ec59007_1512_1_155 p) (ec59007_1512_1_2273 p r c d i) (ec59007_1512_1_2396 p r c d i)

private theorem ec59007_1512_1_2444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_155 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_936 ec59007_1512_1_887) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2329 p r c d i ec59007_1512_1_887 (ec59007_1512_1_155 p) (ec59007_1512_1_2273 p r c d i) (ec59007_1512_1_2396 p r c d i)

private theorem ec59007_1512_1_2445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_887 (ec59007_1512_1_2273 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_887 (ec59007_1512_1_155 p) (ec59007_1512_1_2273 p r c d i) (ec59007_1512_1_2396 p r c d i)

private theorem ec59007_1512_1_2471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_1512_1_155 p))) (Nat.mul (nat_lit 300) ec59007_1512_1_1430) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2336 p r c d i (ec59007_1512_1_155 p) ec59007_1512_1_1430 (nat_lit 300) (ec59007_1512_1_2444 p r c d i)

private theorem ec59007_1512_1_2472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec59007_1512_1_155 p)) (Nat.mul (nat_lit 3) ec59007_1512_1_1435) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2333 p r c d i (ec59007_1512_1_155 p) ec59007_1512_1_1435 (nat_lit 3) (ec59007_1512_1_2443 p r c d i)

private theorem ec59007_1512_1_2497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_874 (ec59007_1512_1_2253 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_874 (ec59007_1512_1_529 p) (ec59007_1512_1_2253 p r c d i) (ec59007_1512_1_2445 p r c d i)

private theorem ec59007_1512_1_2498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_529 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_874) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_874 (ec59007_1512_1_529 p) (ec59007_1512_1_2253 p r c d i) (ec59007_1512_1_2445 p r c d i)

private theorem ec59007_1512_1_2503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_529 p) ec59007_1512_1_1424 → @Eq Real (ec59007_1512_1_529 p) (ec59007_1512_1_220 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1440 ec59007_1512_1_1424) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2330 p r c d i (ec59007_1512_1_220 p) (ec59007_1512_1_529 p) ec59007_1512_1_1440 ec59007_1512_1_1424 (ec59007_1512_1_2471 p r c d i)

private theorem ec59007_1512_1_2528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_531 p) (ec59007_1512_1_263 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1473 ec59007_1512_1_1451) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2408 p r c d i (ec59007_1512_1_2395 p r c d i)

private theorem ec59007_1512_1_2529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1473 ec59007_1512_1_1451) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2528 p r c d i (ec59007_1512_1_428 p)

private theorem ec59007_1512_1_2540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_852 (ec59007_1512_1_2245 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_852 (ec59007_1512_1_83 p) (ec59007_1512_1_2245 p r c d i) (ec59007_1512_1_2497 p r c d i)

private theorem ec59007_1512_1_2557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.mul (Nat.succ (nat_lit 1586990415871999)) ec59007_1512_1_1863) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2332 p r c d i ec59007_1512_1_1863 Bool.false (nat_lit 1586990415871999) (ec59007_1512_1_2529 p r c d i)

private theorem ec59007_1512_1_2586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_813 (ec59007_1512_1_2219 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_813 (ec59007_1512_1_802 p r c d) (ec59007_1512_1_2219 p r c d i) (ec59007_1512_1_2540 p r c d i)

private theorem ec59007_1512_1_2590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) ec59007_1512_1_1721 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1869 ec59007_1512_1_1721) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2339 p r c d i ec59007_1512_1_1869 ec59007_1512_1_1721 Bool.false Bool.false (ec59007_1512_1_2557 p r c d i)

private theorem ec59007_1512_1_2616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_799 (ec59007_1512_1_2192 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_799 (ec59007_1512_1_725 r c d) (ec59007_1512_1_2192 p r c i) (ec59007_1512_1_2586 p r c d i)

private theorem ec59007_1512_1_2658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_784 (ec59007_1512_1_2182 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_784 (ec59007_1512_1_490 p) (ec59007_1512_1_2182 p r c i) (ec59007_1512_1_2616 p r c d i)

private theorem ec59007_1512_1_2660 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_490 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_784) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_784 (ec59007_1512_1_490 p) (ec59007_1512_1_2182 p r c i) (ec59007_1512_1_2616 p r c d i)

private theorem ec59007_1512_1_2689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_769 (ec59007_1512_1_2176 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_769 (ec59007_1512_1_161 p) (ec59007_1512_1_2176 p r c i) (ec59007_1512_1_2658 p r c d i)

private theorem ec59007_1512_1_2691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_161 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_769) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_769 (ec59007_1512_1_161 p) (ec59007_1512_1_2176 p r c i) (ec59007_1512_1_2658 p r c d i)

private theorem ec59007_1512_1_2693 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_529 p) (ec59007_1512_1_220 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1440 ec59007_1512_1_1424) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2503 p r c d i (ec59007_1512_1_2498 p r c d i)

private theorem ec59007_1512_1_2694 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1440 ec59007_1512_1_1424) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2693 p r c d i (ec59007_1512_1_429 p)

private theorem ec59007_1512_1_2718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1512_1_1851) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2332 p r c d i ec59007_1512_1_1851 Bool.false (nat_lit 65535) (ec59007_1512_1_2694 p r c d i)

private theorem ec59007_1512_1_2722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_760 (ec59007_1512_1_2168 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_760 (ec59007_1512_1_627 p) (ec59007_1512_1_2168 p r c i) (ec59007_1512_1_2689 p r c d i)

private theorem ec59007_1512_1_2760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_484 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_936 ec59007_1512_1_752) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2329 p r c d i ec59007_1512_1_752 (ec59007_1512_1_484 p) (ec59007_1512_1_2159 p r c i) (ec59007_1512_1_2722 p r c d i)

private theorem ec59007_1512_1_2761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_752 (ec59007_1512_1_2159 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_752 (ec59007_1512_1_484 p) (ec59007_1512_1_2159 p r c i) (ec59007_1512_1_2722 p r c d i)

private theorem ec59007_1512_1_2782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_130 p) ec59007_1512_1_1249 → @Eq Real (ec59007_1512_1_484 p) (ec59007_1512_1_130 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1353 ec59007_1512_1_1249) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2331 p r c d i (ec59007_1512_1_484 p) (ec59007_1512_1_130 p) ec59007_1512_1_1353 ec59007_1512_1_1249 (ec59007_1512_1_2760 p r c d i)

private theorem ec59007_1512_1_2794 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_732 (ec59007_1512_1_2147 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_732 (ec59007_1512_1_176 p) (ec59007_1512_1_2147 p r c i) (ec59007_1512_1_2761 p r c d i)

private theorem ec59007_1512_1_2831 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_946 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_708) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_708 (ec59007_1512_1_946 p) (ec59007_1512_1_2134 p r c i) (ec59007_1512_1_2794 p r c d i)

private theorem ec59007_1512_1_2832 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_708 (ec59007_1512_1_2134 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_708 (ec59007_1512_1_946 p) (ec59007_1512_1_2134 p r c i) (ec59007_1512_1_2794 p r c d i)

private theorem ec59007_1512_1_2870 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_683 (ec59007_1512_1_2112 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_683 (ec59007_1512_1_1076 p) (ec59007_1512_1_2112 p r c i) (ec59007_1512_1_2832 p r c d i)

private theorem ec59007_1512_1_2871 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_1076 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_936 ec59007_1512_1_683) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2329 p r c d i ec59007_1512_1_683 (ec59007_1512_1_1076 p) (ec59007_1512_1_2112 p r c i) (ec59007_1512_1_2832 p r c d i)

private theorem ec59007_1512_1_2903 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_161 p) ec59007_1512_1_1375 → @Eq Real (ec59007_1512_1_161 p) (ec59007_1512_1_1076 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1315 ec59007_1512_1_1375) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2330 p r c d i (ec59007_1512_1_1076 p) (ec59007_1512_1_161 p) ec59007_1512_1_1315 ec59007_1512_1_1375 (ec59007_1512_1_2871 p r c d i)

private theorem ec59007_1512_1_2905 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_51 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_936 ec59007_1512_1_670) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2329 p r c d i ec59007_1512_1_670 (ec59007_1512_1_51 p) (ec59007_1512_1_2100 p r c i) (ec59007_1512_1_2870 p r c d i)

private theorem ec59007_1512_1_2906 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_51 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_670) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_670 (ec59007_1512_1_51 p) (ec59007_1512_1_2100 p r c i) (ec59007_1512_1_2870 p r c d i)

private theorem ec59007_1512_1_2907 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_670 (ec59007_1512_1_2100 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_670 (ec59007_1512_1_51 p) (ec59007_1512_1_2100 p r c i) (ec59007_1512_1_2870 p r c d i)

private theorem ec59007_1512_1_2939 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec59007_1512_1_51 p))) (Nat.mul (nat_lit 3) ec59007_1512_1_1285) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2336 p r c d i (ec59007_1512_1_51 p) ec59007_1512_1_1285 (nat_lit 3) (ec59007_1512_1_2905 p r c d i)

private theorem ec59007_1512_1_2949 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_493 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_641) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_641 (ec59007_1512_1_493 p) (ec59007_1512_1_2091 p r c i) (ec59007_1512_1_2907 p r c d i)

private theorem ec59007_1512_1_2951 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_641 (ec59007_1512_1_2091 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_641 (ec59007_1512_1_493 p) (ec59007_1512_1_2091 p r c i) (ec59007_1512_1_2907 p r c d i)

private theorem ec59007_1512_1_2979 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_493 p) ec59007_1512_1_1260 → @Eq Real (ec59007_1512_1_493 p) (ec59007_1512_1_140 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1308 ec59007_1512_1_1260) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2330 p r c d i (ec59007_1512_1_140 p) (ec59007_1512_1_493 p) ec59007_1512_1_1308 ec59007_1512_1_1260 (ec59007_1512_1_2939 p r c d i)

private theorem ec59007_1512_1_2990 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_59 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_626) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_626 (ec59007_1512_1_59 p) (ec59007_1512_1_2085 p r c i) (ec59007_1512_1_2951 p r c d i)

private theorem ec59007_1512_1_2991 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_59 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_936 ec59007_1512_1_626) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2329 p r c d i ec59007_1512_1_626 (ec59007_1512_1_59 p) (ec59007_1512_1_2085 p r c i) (ec59007_1512_1_2951 p r c d i)

private theorem ec59007_1512_1_2992 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_626 (ec59007_1512_1_2085 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_626 (ec59007_1512_1_59 p) (ec59007_1512_1_2085 p r c i) (ec59007_1512_1_2951 p r c d i)

private theorem ec59007_1512_1_3024 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec59007_1512_1_59 p))) (Nat.mul (nat_lit 1000) ec59007_1512_1_1240) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2350 p r c d i (nat_lit 1000) (ec59007_1512_1_2991 p r c d i)

private theorem ec59007_1512_1_3025 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 995) (ec59007_1512_1_59 p))) (Nat.mul (nat_lit 995) ec59007_1512_1_1240) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2350 p r c d i (nat_lit 995) (ec59007_1512_1_2991 p r c d i)

private theorem ec59007_1512_1_3026 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_1512_1_59 p)) (Nat.mul (nat_lit 300) ec59007_1512_1_1242) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2333 p r c d i (ec59007_1512_1_59 p) ec59007_1512_1_1242 (nat_lit 300) (ec59007_1512_1_2990 p r c d i)

private theorem ec59007_1512_1_3033 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_495 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_606) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_606 (ec59007_1512_1_495 p) (ec59007_1512_1_2072 p r c i) (ec59007_1512_1_2992 p r c d i)

private theorem ec59007_1512_1_3034 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_606 (ec59007_1512_1_2072 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_606 (ec59007_1512_1_495 p) (ec59007_1512_1_2072 p r c i) (ec59007_1512_1_2992 p r c d i)

private theorem ec59007_1512_1_3035 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_495 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_936 ec59007_1512_1_606) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2329 p r c d i ec59007_1512_1_606 (ec59007_1512_1_495 p) (ec59007_1512_1_2072 p r c i) (ec59007_1512_1_2992 p r c d i)

private theorem ec59007_1512_1_3064 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_495 p) ec59007_1512_1_1234 → @Eq Real (ec59007_1512_1_495 p) (ec59007_1512_1_143 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1256 ec59007_1512_1_1234) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2330 p r c d i (ec59007_1512_1_143 p) (ec59007_1512_1_495 p) ec59007_1512_1_1256 ec59007_1512_1_1234 (ec59007_1512_1_3024 p r c d i)

private theorem ec59007_1512_1_3065 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_490 p) ec59007_1512_1_1388 → @Eq Real (ec59007_1512_1_490 p) (ec59007_1512_1_131 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1252 ec59007_1512_1_1388) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2330 p r c d i (ec59007_1512_1_131 p) (ec59007_1512_1_490 p) ec59007_1512_1_1252 ec59007_1512_1_1388 (ec59007_1512_1_3025 p r c d i)

private theorem ec59007_1512_1_3075 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_51 p) ec59007_1512_1_1296 → @Eq Real (ec59007_1512_1_51 p) (ec59007_1512_1_495 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1221 ec59007_1512_1_1296) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2330 p r c d i (ec59007_1512_1_495 p) (ec59007_1512_1_51 p) ec59007_1512_1_1221 ec59007_1512_1_1296 (ec59007_1512_1_3035 p r c d i)

private theorem ec59007_1512_1_3080 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_583 (ec59007_1512_1_2062 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_583 (ec59007_1512_1_501 p) (ec59007_1512_1_2062 p r c i) (ec59007_1512_1_3034 p r c d i)

private theorem ec59007_1512_1_3082 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_501 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_936 ec59007_1512_1_583) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2329 p r c d i ec59007_1512_1_583 (ec59007_1512_1_501 p) (ec59007_1512_1_2062 p r c i) (ec59007_1512_1_3034 p r c d i)

private theorem ec59007_1512_1_3110 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_543 p) ec59007_1512_1_1191 → @Eq Real (ec59007_1512_1_543 p) (ec59007_1512_1_501 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1214 ec59007_1512_1_1191) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2330 p r c d i (ec59007_1512_1_501 p) (ec59007_1512_1_543 p) ec59007_1512_1_1214 ec59007_1512_1_1191 (ec59007_1512_1_3082 p r c d i)

private theorem ec59007_1512_1_3113 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_564 (ec59007_1512_1_2044 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_564 (ec59007_1512_1_543 p) (ec59007_1512_1_2044 p r c i) (ec59007_1512_1_3080 p r c d i)

private theorem ec59007_1512_1_3114 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_543 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_564) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_564 (ec59007_1512_1_543 p) (ec59007_1512_1_2044 p r c i) (ec59007_1512_1_3080 p r c d i)

private theorem ec59007_1512_1_3147 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_553 (ec59007_1512_1_2027 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_553 (ec59007_1512_1_99 p i) (ec59007_1512_1_2027 p r c) (ec59007_1512_1_3113 p r c d i)

private theorem ec59007_1512_1_3183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_518 (ec59007_1512_1_2004 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_518 (ec59007_1512_1_502 p) (ec59007_1512_1_2004 p r c) (ec59007_1512_1_3147 p r c d i)

private theorem ec59007_1512_1_3185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_502 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_936 ec59007_1512_1_518) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2329 p r c d i ec59007_1512_1_518 (ec59007_1512_1_502 p) (ec59007_1512_1_2004 p r c) (ec59007_1512_1_3147 p r c d i)

private theorem ec59007_1512_1_3209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_547 p) ec59007_1512_1_1145 → @Eq Real (ec59007_1512_1_547 p) (ec59007_1512_1_502 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1160 ec59007_1512_1_1145) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2330 p r c d i (ec59007_1512_1_502 p) (ec59007_1512_1_547 p) ec59007_1512_1_1160 ec59007_1512_1_1145 (ec59007_1512_1_3185 p r c d i)

private theorem ec59007_1512_1_3210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_547 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_496) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_496 (ec59007_1512_1_547 p) (ec59007_1512_1_1978 p r c) (ec59007_1512_1_3183 p r c d i)

private theorem ec59007_1512_1_3212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_496 (ec59007_1512_1_1978 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_496 (ec59007_1512_1_547 p) (ec59007_1512_1_1978 p r c) (ec59007_1512_1_3183 p r c d i)

private theorem ec59007_1512_1_3229 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_467 (ec59007_1512_1_1928 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_467 (ec59007_1512_1_822 p) (ec59007_1512_1_1928 p r c) (ec59007_1512_1_3212 p r c d i)

private theorem ec59007_1512_1_3230 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_822 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_936 ec59007_1512_1_467) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2329 p r c d i ec59007_1512_1_467 (ec59007_1512_1_822 p) (ec59007_1512_1_1928 p r c) (ec59007_1512_1_3212 p r c d i)

private theorem ec59007_1512_1_3259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_946 p) ec59007_1512_1_1319 → @Eq Real (ec59007_1512_1_946 p) (ec59007_1512_1_822 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1132 ec59007_1512_1_1319) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2330 p r c d i (ec59007_1512_1_822 p) (ec59007_1512_1_946 p) ec59007_1512_1_1132 ec59007_1512_1_1319 (ec59007_1512_1_3230 p r c d i)

private theorem ec59007_1512_1_3262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_446 (ec59007_1512_1_1874 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_446 (ec59007_1512_1_620 r c) (ec59007_1512_1_1874 p r c) (ec59007_1512_1_3229 p r c d i)

private theorem ec59007_1512_1_3292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_405 (ec59007_1512_1_1746 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_405 (ec59007_1512_1_721 p r c) (ec59007_1512_1_1746 p r c) (ec59007_1512_1_3262 p r c d i)

private theorem ec59007_1512_1_3316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_380 (ec59007_1512_1_1580 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_380 (ec59007_1512_1_533 p) (ec59007_1512_1_1580 p r c) (ec59007_1512_1_3292 p r c d i)

private theorem ec59007_1512_1_3317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_533 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_380) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_380 (ec59007_1512_1_533 p) (ec59007_1512_1_1580 p r c) (ec59007_1512_1_3292 p r c d i)

private theorem ec59007_1512_1_3318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_533 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_936 ec59007_1512_1_380) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2329 p r c d i ec59007_1512_1_380 (ec59007_1512_1_533 p) (ec59007_1512_1_1580 p r c) (ec59007_1512_1_3292 p r c d i)

private theorem ec59007_1512_1_3338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_533 p))) ec59007_1512_1_1083 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_533 p) ec59007_1512_1_1083 (ec59007_1512_1_3317 p r c d i)

private theorem ec59007_1512_1_3341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_308 (ec59007_1512_1_1489 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_308 (ec59007_1512_1_451 r) (ec59007_1512_1_1489 p r c) (ec59007_1512_1_3316 p r c d i)

private theorem ec59007_1512_1_3346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_223 p) ec59007_1512_1_1446 → @Eq Real (ec59007_1512_1_533 p) (ec59007_1512_1_223 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1087 ec59007_1512_1_1446) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2331 p r c d i (ec59007_1512_1_533 p) (ec59007_1512_1_223 p) ec59007_1512_1_1087 ec59007_1512_1_1446 (ec59007_1512_1_3318 p r c d i)

private theorem ec59007_1512_1_3367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_161 p) (ec59007_1512_1_1076 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1315 ec59007_1512_1_1375) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2903 p r c d i (ec59007_1512_1_2691 p r c d i)

private theorem ec59007_1512_1_3369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1315 ec59007_1512_1_1375) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3367 p r c d i (ec59007_1512_1_1155 p)

private theorem ec59007_1512_1_3375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_574 p) ec59007_1512_1_1055 → @Eq Real (ec59007_1512_1_574 p) (ec59007_1512_1_540 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1083 ec59007_1512_1_1055) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2330 p r c d i (ec59007_1512_1_540 p) (ec59007_1512_1_574 p) ec59007_1512_1_1083 ec59007_1512_1_1055 (ec59007_1512_1_3338 p r c d i)

private theorem ec59007_1512_1_3376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_262 (ec59007_1512_1_1311 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_262 (ec59007_1512_1_574 p) (ec59007_1512_1_1311 p r c) (ec59007_1512_1_3341 p r c d i)

private theorem ec59007_1512_1_3378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_574 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_262) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_262 (ec59007_1512_1_574 p) (ec59007_1512_1_1311 p r c) (ec59007_1512_1_3341 p r c d i)

private theorem ec59007_1512_1_3401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_171 (ec59007_1512_1_949 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_171 (ec59007_1512_1_602 r c) (ec59007_1512_1_949 p) (ec59007_1512_1_3376 p r c d i)

private theorem ec59007_1512_1_3404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1784) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2332 p r c d i ec59007_1512_1_1784 Bool.false (nat_lit 6553599) (ec59007_1512_1_3369 p r c d i)

private theorem ec59007_1512_1_3427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_104 (ec59007_1512_1_696 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_104 ec59007_1512_1_488 (ec59007_1512_1_696 p) (ec59007_1512_1_3401 p r c d i)

private theorem ec59007_1512_1_3428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1512_1_488) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_936 ec59007_1512_1_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2329 p r c d i ec59007_1512_1_104 ec59007_1512_1_488 (ec59007_1512_1_696 p) (ec59007_1512_1_3401 p r c d i)

private theorem ec59007_1512_1_3450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_14 ec59007_1512_1_332 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_14 (ec59007_1512_1_532 p) ec59007_1512_1_332 (ec59007_1512_1_3427 p r c d i)

private theorem ec59007_1512_1_3451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_532 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_14) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_14 (ec59007_1512_1_532 p) ec59007_1512_1_332 (ec59007_1512_1_3427 p r c d i)

private theorem ec59007_1512_1_3455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_1512_1_488)) (Nat.mul (nat_lit 100) ec59007_1512_1_1005) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2336 p r c d i ec59007_1512_1_488 ec59007_1512_1_1005 (nat_lit 100) (ec59007_1512_1_3428 p r c d i)

private theorem ec59007_1512_1_3466 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_490 p) (ec59007_1512_1_131 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1252 ec59007_1512_1_1388) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3065 p r c d i (ec59007_1512_1_2660 p r c d i)

private theorem ec59007_1512_1_3467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1252 ec59007_1512_1_1388) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3466 p r c d i (ec59007_1512_1_387 p)

private theorem ec59007_1512_1_3478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) ec59007_1512_1_133 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1170992241963728331716312917856470963480)) (ec59007_1512_1_3450 p r c d i)

private theorem ec59007_1512_1_3489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) ec59007_1512_1_186 ec59007_1512_1_982 → @LT.lt Real Real.instLT ec59007_1512_1_519 ec59007_1512_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1026 ec59007_1512_1_982) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2334 p r c d i ec59007_1512_1_519 ec59007_1512_1_186 ec59007_1512_1_1026 ec59007_1512_1_982 (ec59007_1512_1_3455 p r c d i)

private theorem ec59007_1512_1_3493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1776) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2332 p r c d i ec59007_1512_1_1776 Bool.false (nat_lit 6553599) (ec59007_1512_1_3467 p r c d i)

private theorem ec59007_1512_1_3504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec59007_1512_1_133) (Nat.mul (nat_lit 70) ec59007_1512_1_972) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2346 p r c d i (nat_lit 70) (ec59007_1512_1_3478 p r c d i)

private theorem ec59007_1512_1_3511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) ec59007_1512_1_1546 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1791 ec59007_1512_1_1546) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2339 p r c d i ec59007_1512_1_1791 ec59007_1512_1_1546 Bool.false Bool.false (ec59007_1512_1_3493 p r c d i)

private theorem ec59007_1512_1_3516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_133 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add (nat_lit 0) ec59007_1512_1_972) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2334 p r c d i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_133 (nat_lit 0) ec59007_1512_1_972 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1512_1_2327 p r c d i)) (ec59007_1512_1_3478 p r c d i)

private theorem ec59007_1512_1_3517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add (nat_lit 0) ec59007_1512_1_972) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3516 p r c d i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec59007_1512_1_3531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_533 p) (ec59007_1512_1_223 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1087 ec59007_1512_1_1446) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3346 p r c d i (ec59007_1512_1_2472 p r c d i)

private theorem ec59007_1512_1_3532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1087 ec59007_1512_1_1446) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3531 p r c d i (ec59007_1512_1_427 p)

private theorem ec59007_1512_1_3539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.mul (Nat.succ (nat_lit 292748060490932082881441538075869708287)) ec59007_1512_1_985) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2332 p r c d i ec59007_1512_1_985 Bool.true (nat_lit 292748060490932082881441538075869708287) (ec59007_1512_1_3517 p r c d i)

private theorem ec59007_1512_1_3556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1736) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2332 p r c d i ec59007_1512_1_1736 Bool.false (nat_lit 6553599) (ec59007_1512_1_3532 p r c d i)

private theorem ec59007_1512_1_3560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_484 p) (ec59007_1512_1_130 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1353 ec59007_1512_1_1249) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2782 p r c d i (ec59007_1512_1_3026 p r c d i)

private theorem ec59007_1512_1_3561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1353 ec59007_1512_1_1249) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3560 p r c d i (ec59007_1512_1_390 p)

private theorem ec59007_1512_1_3562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_532 p) (ec59007_1512_1_214 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1469 ec59007_1512_1_996) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2407 p r c d i (ec59007_1512_1_3451 p r c d i)

private theorem ec59007_1512_1_3563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1469 ec59007_1512_1_996) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3562 p r c d i (ec59007_1512_1_426 p)

private theorem ec59007_1512_1_3565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) ec59007_1512_1_1512 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1018 ec59007_1512_1_1512) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2339 p r c d i ec59007_1512_1_1018 ec59007_1512_1_1512 Bool.true Bool.true (ec59007_1512_1_3539 p r c d i)

private theorem ec59007_1512_1_3584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) ec59007_1512_1_1674 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1748 ec59007_1512_1_1674) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2339 p r c d i ec59007_1512_1_1748 ec59007_1512_1_1674 Bool.false Bool.false (ec59007_1512_1_3556 p r c d i)

private theorem ec59007_1512_1_3587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1752) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2332 p r c d i ec59007_1512_1_1752 Bool.false (nat_lit 6553599) (ec59007_1512_1_3561 p r c d i)

private theorem ec59007_1512_1_3588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1705) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2332 p r c d i ec59007_1512_1_1705 Bool.false (nat_lit 6553599) (ec59007_1512_1_3563 p r c d i)

private theorem ec59007_1512_1_3602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) ec59007_1512_1_1855 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1765 ec59007_1512_1_1855) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2339 p r c d i ec59007_1512_1_1765 ec59007_1512_1_1855 Bool.false Bool.false (ec59007_1512_1_3587 p r c d i)

private theorem ec59007_1512_1_3623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_493 p) (ec59007_1512_1_140 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1308 ec59007_1512_1_1260) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2979 p r c d i (ec59007_1512_1_2949 p r c d i)

private theorem ec59007_1512_1_3624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1308 ec59007_1512_1_1260) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3623 p r c d i (ec59007_1512_1_391 p)

private theorem ec59007_1512_1_3637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1724) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2332 p r c d i ec59007_1512_1_1724 Bool.false (nat_lit 6553599) (ec59007_1512_1_3624 p r c d i)

private theorem ec59007_1512_1_3648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_51 p) (ec59007_1512_1_495 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1221 ec59007_1512_1_1296) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3075 p r c d i (ec59007_1512_1_2906 p r c d i)

private theorem ec59007_1512_1_3649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1221 ec59007_1512_1_1296) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3648 p r c d i (ec59007_1512_1_575 p)

private theorem ec59007_1512_1_3658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_1512_1_1695) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2332 p r c d i ec59007_1512_1_1695 Bool.false (nat_lit 19660799) (ec59007_1512_1_3649 p r c d i)

private theorem ec59007_1512_1_3667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) ec59007_1512_1_1797 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1706 ec59007_1512_1_1797) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2339 p r c d i ec59007_1512_1_1706 ec59007_1512_1_1797 Bool.false Bool.false (ec59007_1512_1_3658 p r c d i)

private theorem ec59007_1512_1_3682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_495 p) (ec59007_1512_1_143 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1256 ec59007_1512_1_1234) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3064 p r c d i (ec59007_1512_1_3033 p r c d i)

private theorem ec59007_1512_1_3683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1256 ec59007_1512_1_1234) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3682 p r c d i (ec59007_1512_1_389 p)

private theorem ec59007_1512_1_3691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_946 p) (ec59007_1512_1_822 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1132 ec59007_1512_1_1319) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3259 p r c d i (ec59007_1512_1_2831 p r c d i)

private theorem ec59007_1512_1_3693 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_1512_1_1689) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2332 p r c d i ec59007_1512_1_1689 Bool.false (nat_lit 19660799) (ec59007_1512_1_3683 p r c d i)

private theorem ec59007_1512_1_3698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1132 ec59007_1512_1_1319) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3691 p r c d i (ec59007_1512_1_2250 p)

private theorem ec59007_1512_1_3705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) ec59007_1512_1_1739 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1697 ec59007_1512_1_1739) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2339 p r c d i ec59007_1512_1_1697 ec59007_1512_1_1739 Bool.false Bool.false (ec59007_1512_1_3693 p r c d i)

private theorem ec59007_1512_1_3710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1662) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2332 p r c d i ec59007_1512_1_1662 Bool.false (nat_lit 6553599) (ec59007_1512_1_3698 p r c d i)

private theorem ec59007_1512_1_3718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1869 ec59007_1512_1_1721) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2590 p r c d i (ec59007_1512_1_3588 p r c d i)

private theorem ec59007_1512_1_3724 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_543 p) (ec59007_1512_1_501 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1214 ec59007_1512_1_1191) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3110 p r c d i (ec59007_1512_1_3114 p r c d i)

private theorem ec59007_1512_1_3725 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1214 ec59007_1512_1_1191) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3724 p r c d i (ec59007_1512_1_523 p)

private theorem ec59007_1512_1_3733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.mul (Nat.succ (nat_lit 24215551999)) ec59007_1512_1_1647) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2332 p r c d i ec59007_1512_1_1647 Bool.false (nat_lit 24215551999) (ec59007_1512_1_3725 p r c d i)

private theorem ec59007_1512_1_3765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1765 ec59007_1512_1_1855) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3602 p r c d i (ec59007_1512_1_2718 p r c d i)

private theorem ec59007_1512_1_3772 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_547 p) (ec59007_1512_1_502 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1160 ec59007_1512_1_1145) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3209 p r c d i (ec59007_1512_1_3210 p r c d i)

private theorem ec59007_1512_1_3773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1160 ec59007_1512_1_1145) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3772 p r c d i (ec59007_1512_1_525 p)

private theorem ec59007_1512_1_3777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) ec59007_1512_1_2018 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_2019 ec59007_1512_1_2018) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2339 p r c d i ec59007_1512_1_2019 ec59007_1512_1_2018 Bool.false Bool.false (ec59007_1512_1_3765 p r c d i)

private theorem ec59007_1512_1_3779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.mul (Nat.succ (nat_lit 15869904158759321599)) ec59007_1512_1_1602) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2332 p r c d i ec59007_1512_1_1602 Bool.false (nat_lit 15869904158759321599) (ec59007_1512_1_3773 p r c d i)

private theorem ec59007_1512_1_3781 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) ec59007_1512_1_1657 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1610 ec59007_1512_1_1657) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2339 p r c d i ec59007_1512_1_1610 ec59007_1512_1_1657 Bool.false Bool.false (ec59007_1512_1_3779 p r c d i)

private theorem ec59007_1512_1_3821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_574 p) (ec59007_1512_1_540 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1083 ec59007_1512_1_1055) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3375 p r c d i (ec59007_1512_1_3378 p r c d i)

private theorem ec59007_1512_1_3823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1083 ec59007_1512_1_1055) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3821 p r c d i (ec59007_1512_1_534 p)

private theorem ec59007_1512_1_3830 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1533) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2332 p r c d i ec59007_1512_1_1533 Bool.false (nat_lit 6553599) (ec59007_1512_1_3823 p r c d i)

private theorem ec59007_1512_1_3877 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT ec59007_1512_1_519 ec59007_1512_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1026 ec59007_1512_1_982) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3489 p r c d i (ec59007_1512_1_3504 p r c d i)

private theorem ec59007_1512_1_3878 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1026 ec59007_1512_1_982) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3877 p r c d i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

private theorem ec59007_1512_1_3883 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1512_1_1493) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2332 p r c d i ec59007_1512_1_1493 Bool.true (nat_lit 65535) (ec59007_1512_1_3878 p r c d i)

private theorem ec59007_1512_1_3906 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1706 ec59007_1512_1_1797) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3667 p r c d i (ec59007_1512_1_3404 p r c d i)

private theorem ec59007_1512_1_3929 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1748 ec59007_1512_1_1674) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3584 p r c d i (ec59007_1512_1_3710 p r c d i)

private theorem ec59007_1512_1_3932 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1697 ec59007_1512_1_1739) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3705 p r c d i (ec59007_1512_1_3637 p r c d i)

private theorem ec59007_1512_1_3975 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1791 ec59007_1512_1_1546) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3511 p r c d i (ec59007_1512_1_3830 p r c d i)

private theorem ec59007_1512_1_3977 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) ec59007_1512_1_1982 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1972 ec59007_1512_1_1982) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2339 p r c d i ec59007_1512_1_1972 ec59007_1512_1_1982 Bool.false Bool.false (ec59007_1512_1_3975 p r c d i)

private theorem ec59007_1512_1_3979 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_2019 ec59007_1512_1_2018) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3777 p r c d i (ec59007_1512_1_3718 p r c d i)

private theorem ec59007_1512_1_3981 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) ec59007_1512_1_2105 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_2136 ec59007_1512_1_2105) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2339 p r c d i ec59007_1512_1_2136 ec59007_1512_1_2105 Bool.false Bool.false (ec59007_1512_1_3979 p r c d i)

private theorem ec59007_1512_1_3982 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1610 ec59007_1512_1_1657) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3781 p r c d i (ec59007_1512_1_3733 p r c d i)

private theorem ec59007_1512_1_3984 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) ec59007_1512_1_1984 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1963 ec59007_1512_1_1984) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2339 p r c d i ec59007_1512_1_1963 ec59007_1512_1_1984 Bool.false Bool.false (ec59007_1512_1_3982 p r c d i)

private theorem ec59007_1512_1_3988 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1018 ec59007_1512_1_1512) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3565 p r c d i (ec59007_1512_1_3883 p r c d i)

private theorem ec59007_1512_1_3989 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) ec59007_1512_1_1998 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1781 ec59007_1512_1_1998) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2339 p r c d i ec59007_1512_1_1781 ec59007_1512_1_1998 Bool.true Bool.false (ec59007_1512_1_3988 p r c d i)

private theorem ec59007_1512_1_4023 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1781 ec59007_1512_1_1998) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3989 p r c d i (ec59007_1512_1_3906 p r c d i)

private theorem ec59007_1512_1_4024 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1972 ec59007_1512_1_1982) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3977 p r c d i (ec59007_1512_1_3929 p r c d i)

private theorem ec59007_1512_1_4026 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) ec59007_1512_1_2104 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_2077 ec59007_1512_1_2104) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2339 p r c d i ec59007_1512_1_2077 ec59007_1512_1_2104 Bool.true Bool.false (ec59007_1512_1_4023 p r c d i)

private theorem ec59007_1512_1_4032 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1963 ec59007_1512_1_1984) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3984 p r c d i (ec59007_1512_1_3932 p r c d i)

private theorem ec59007_1512_1_4049 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_2136 ec59007_1512_1_2105) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3981 p r c d i (ec59007_1512_1_4024 p r c d i)

private theorem ec59007_1512_1_4062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_2077 ec59007_1512_1_2104) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4026 p r c d i (ec59007_1512_1_4032 p r c d i)

private theorem ec59007_1512_1_4064 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) ec59007_1512_1_2275 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_2215 ec59007_1512_1_2275) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2339 p r c d i ec59007_1512_1_2215 ec59007_1512_1_2275 Bool.true Bool.false (ec59007_1512_1_4062 p r c d i)

private theorem ec59007_1512_1_4072 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_2215 ec59007_1512_1_2275) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4064 p r c d i (ec59007_1512_1_4049 p r c d i)

private theorem ec59007_1512_1_4073_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) ec59007_1512_1_2375 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_2361 ec59007_1512_1_2375) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2339 p r c d i ec59007_1512_1_2361 ec59007_1512_1_2375 Bool.true Bool.true (ec59007_1512_1_4072 p r c d i)

open OAI.NumberTheory.Transcendence.Tensor

end OAI.NumberTheory.ABC.Effective.Price
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4073_q842_oai := @OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4073_q842_oai
