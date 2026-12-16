-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_2824_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:35:50.720746+00:00
-- url     : https://prove2.me/submissions/15fde45d-d258-4d48-bc19-83fe97db668f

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
import Theorems.hex_61.hex_33.Thm_OAI_NumberTheory_ABC_Scale_mstar_le_q842
import Theorems.hex_93.hex_6d.Thm_OAI_NumberTheory_ABC_Scale_mstar_pos_q842
import Theorems.hex_32.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natEq_q842
import Theorems.hex_ce.hex_bc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt_q842
import Theorems.hex_e8.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_q842
import Theorems.hex_71.hex_8a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist_q842
import Theorems.hex_d2.hex_ed.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join_q842
import Theorems.hex_30.hex_b3.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left_q842
import Theorems.hex_57.hex_3a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge_q842
import Theorems.hex_04.hex_04.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right_q842
import Theorems.hex_2c.hex_36.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_scale_q842
import Theorems.hex_0d.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_single_q842
import Theorems.hex_d3.hex_fa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeL_q842
import Theorems.hex_5a.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeR_q842
import Theorems.hex_fa.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_q842
import Theorems.hex_d0.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_fd.hex_50.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_q842
import Theorems.hex_1f.hex_24.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_q842
import Theorems.hex_b9.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_q842
import Theorems.hex_c9.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_q842
import Theorems.hex_7b.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_q842
import Theorems.hex_e5.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_q842
import Theorems.hex_fc.hex_ff.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_q842
import Theorems.hex_7a.hex_15.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_q842
import Theorems.hex_b3.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_q842
import Theorems.hex_65.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_q842
import Theorems.hex_5c.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_q842
import Theorems.hex_a4.hex_f8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_q842
import Theorems.hex_52.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_q842
import Theorems.hex_d2.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_q842
import Theorems.hex_af.hex_69.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_q842
import Theorems.hex_a4.hex_02.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_q842
import Theorems.hex_c4.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_q842
import Theorems.hex_b1.hex_5b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_q842
import Theorems.hex_5c.hex_ee.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_q842
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_85.hex_e0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_72.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_de.hex_35.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_20.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_pow_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_77.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842

section
-- module Solutions.OAIQ842AE.ABC_ScaleBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic bounds for scale parameters
-/

section
namespace OAI.NumberTheory.ABC.Scale

variable (σ : Scale)

instance instNeZeroNatMstar : NeZero σ.mstar := ⟨σ.mstar_pos_q842.ne'⟩

end OAI.NumberTheory.ABC.Scale
end
end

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

private theorem ec59007_541_1_10 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

private theorem ec59007_541_1_17 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec59007_541_1_24 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_541_1_17 p).1

private theorem ec59007_541_1_41 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec59007_541_1_51 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_541_1_17 p).2.2.2.2.2

private theorem ec59007_541_1_54 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_541_1_51 p).1

private theorem ec59007_541_1_70 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_47 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_47 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_47 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_47 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_47 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_47 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_47 p) → @LE.le Real Real.instLE (ec59007_541_1_47 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_47 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_541_1_47 p)

private theorem ec59007_541_1_101 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) ec59007_541_1_34)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) ec59007_541_1_34) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow_q842 (OAI.NumberTheory.ABC.Effective.Params.k p) ec59007_541_1_34

private theorem ec59007_541_1_107 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_541_1_76) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_541_1_76 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_76 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec59007_541_1_76

private theorem ec59007_541_1_119 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_541_1_76) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec59007_541_1_76

private theorem ec59007_541_1_121 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_541_1_76) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_541_1_76 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_76 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec59007_541_1_76

private theorem ec59007_541_1_128 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_541_1_76), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 s ec59007_541_1_76 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec59007_541_1_76

private theorem ec59007_541_1_132 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_541_1_76) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_541_1_76 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_541_1_76 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec59007_541_1_76 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_541_1_76 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec59007_541_1_76

private theorem ec59007_541_1_200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_4 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_4 p) ec59007_541_1_49)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_4 p) ec59007_541_1_49)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_541_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_4 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_4 p) → @LE.le Real Real.instLE (ec59007_541_1_4 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_4 p) ec59007_541_1_49) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_541_1_4 p) ec59007_541_1_49 ((by decide +kernel))).2

private theorem ec59007_541_1_213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_47 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_47 p) ec59007_541_1_36)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_47 p) ec59007_541_1_36)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_541_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_47 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_47 p) → @LE.le Real Real.instLE (ec59007_541_1_47 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_47 p) ec59007_541_1_36) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_541_1_70 p ec59007_541_1_36 ((by decide +kernel))).2

private theorem ec59007_541_1_214 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_46 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_46 p) ec59007_541_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_46 p) ec59007_541_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_541_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_46 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_46 p) → @LE.le Real Real.instLE (ec59007_541_1_46 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_46 p) ec59007_541_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_541_1_46 p) ec59007_541_1_30 ((by decide +kernel))).2

private theorem ec59007_541_1_215 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_47 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_47 p) ec59007_541_1_34)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_47 p) ec59007_541_1_34)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_541_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_47 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_47 p) → @LE.le Real Real.instLE (ec59007_541_1_47 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_47 p) ec59007_541_1_34) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_541_1_70 p ec59007_541_1_34 ((by decide +kernel))).2

private theorem ec59007_541_1_217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_47 p) ec59007_541_1_36)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_541_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_47 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_541_1_213 p).2.1

private theorem ec59007_541_1_218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_541_1_46 p) ec59007_541_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_541_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_46 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_541_1_214 p).2.1

private theorem ec59007_541_1_247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_241 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec59007_541_1_241 p)

private theorem ec59007_541_1_255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_541_1_250 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_541_1_250 p))) (ec59007_541_1_250 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_541_1_250 p)

private theorem ec59007_541_1_263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_541_1_248 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_541_1_248 p))) (ec59007_541_1_248 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_541_1_248 p)

private theorem ec59007_541_1_264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_541_1_248 p))) (ec59007_541_1_248 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_541_1_263 p).2

private theorem ec59007_541_1_265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_541_1_248 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_541_1_263 p).1

private theorem ec59007_541_1_266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_541_1_250 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_541_1_255 p).1

private theorem ec59007_541_1_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_241 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_64 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_241 p) → @LT.lt Real Real.instLT (ec59007_541_1_64 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_541_1_241 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_64 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_541_1_241 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_541_1_64 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_241 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_64 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_241 p) → @LE.le Real Real.instLE (ec59007_541_1_64 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_541_1_241 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_64 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_541_1_241 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_541_1_64 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_241 p) → @LE.le Real Real.instLE (ec59007_541_1_241 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_541_1_64 p) → @LE.le Real Real.instLE (ec59007_541_1_64 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_241 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_64 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_241 p) (ec59007_541_1_64 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_241 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_64 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_541_1_241 p) (ec59007_541_1_64 p)

private theorem ec59007_541_1_299 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec59007_541_1_231 ec59007_541_1_32) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec59007_541_1_32) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec59007_541_1_32) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec59007_541_1_231 ec59007_541_1_32 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec59007_541_1_300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (ec59007_541_1_15 p)) (@Nat.cast Real Real.instNatCast (ec59007_541_1_237 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natEq_q842 (ec59007_541_1_15 p) (ec59007_541_1_237 p) (ec59007_541_1_51 p).2.1

private theorem ec59007_541_1_322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_314 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_541_1_314 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec59007_541_1_314 p)

private theorem ec59007_541_1_369 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313

private theorem ec59007_541_1_372 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313

private theorem ec59007_541_1_374 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313

private theorem ec59007_541_1_375 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 ec59007_541_1_66 ec59007_541_1_313 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313

private theorem ec59007_541_1_379 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_370 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_370 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_541_1_370

private theorem ec59007_541_1_381 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_370 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_541_1_370

private theorem ec59007_541_1_382 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_541_1_370

private theorem ec59007_541_1_390 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_541_1_45 ec59007_541_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec59007_541_1_45 ec59007_541_1_354) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_45 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec59007_541_1_45 ec59007_541_1_354

private theorem ec59007_541_1_392 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_541_1_45 ec59007_541_1_354 ec59007_541_1_45 ec59007_541_1_354 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec59007_541_1_45 ec59007_541_1_354

private theorem ec59007_541_1_393 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_541_1_45 ec59007_541_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec59007_541_1_45 ec59007_541_1_354) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_45 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec59007_541_1_45 ec59007_541_1_354

private theorem ec59007_541_1_397 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_391 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_541_1_391

private theorem ec59007_541_1_398 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_541_1_391

private theorem ec59007_541_1_430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_541_1_262 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_541_1_266 p) (ec59007_541_1_24 p)

private theorem ec59007_541_1_431 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_122 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394

private theorem ec59007_541_1_435 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394

private theorem ec59007_541_1_438 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 ec59007_541_1_122 ec59007_541_1_394 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394

private theorem ec59007_541_1_439 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_122 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394

private theorem ec59007_541_1_440 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_437

private theorem ec59007_541_1_441 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_541_1_437

private theorem ec59007_541_1_442 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_437

private theorem ec59007_541_1_443 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_541_1_437

private theorem ec59007_541_1_444 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_541_1_437

private theorem ec59007_541_1_445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_253 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_541_1_47 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_541_1_253 p) (ec59007_541_1_47 p) (ec59007_541_1_10 p) (ec59007_541_1_265 p)

private theorem ec59007_541_1_446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_541_1_47 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_541_1_253 p) (ec59007_541_1_47 p) (ec59007_541_1_265 p) (ec59007_541_1_10 p)

private theorem ec59007_541_1_447 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410

private theorem ec59007_541_1_448 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409

private theorem ec59007_541_1_449 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409

private theorem ec59007_541_1_450 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 ec59007_541_1_67 ec59007_541_1_409 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409

private theorem ec59007_541_1_452 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410

private theorem ec59007_541_1_453 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410

private theorem ec59007_541_1_455 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 ec59007_541_1_73 ec59007_541_1_410 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410

private theorem ec59007_541_1_458 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409

private theorem ec59007_541_1_462 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_460 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_460 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_541_1_460

private theorem ec59007_541_1_463 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_461 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_461 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_541_1_461

private theorem ec59007_541_1_464 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_460 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_460 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_541_1_460

private theorem ec59007_541_1_465 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_541_1_461

private theorem ec59007_541_1_466 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_461 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_541_1_461

private theorem ec59007_541_1_469 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_541_1_48 ec59007_541_1_420 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_541_1_48 ec59007_541_1_420) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec59007_541_1_48 ec59007_541_1_420

private theorem ec59007_541_1_470 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_541_1_48 ec59007_541_1_420 ec59007_541_1_48 ec59007_541_1_420 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec59007_541_1_48 ec59007_541_1_420

private theorem ec59007_541_1_471 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_541_1_48 ec59007_541_1_420 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_541_1_48 ec59007_541_1_420) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec59007_541_1_48 ec59007_541_1_420

private theorem ec59007_541_1_474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_541_1_473 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_541_1_473 p))) (ec59007_541_1_473 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_541_1_473 p)

private theorem ec59007_541_1_479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_81 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p)

private theorem ec59007_541_1_480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p) ec59007_541_1_81 (ec59007_541_1_429 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p)

private theorem ec59007_541_1_481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p)

private theorem ec59007_541_1_483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_81 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p)

private theorem ec59007_541_1_484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_482 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_482 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_541_1_482 p)

private theorem ec59007_541_1_485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_482 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_482 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_541_1_482 p)

private theorem ec59007_541_1_486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_482 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_482 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_541_1_482 p)

private theorem ec59007_541_1_493 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_541_1_52) ec59007_541_1_158 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_541_1_52)) (Nat.mul n ec59007_541_1_158) :=
  ec59007_541_1_443 ec59007_541_1_52 ec59007_541_1_158

private theorem ec59007_541_1_495 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 ec59007_541_1_487 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_541_1_76 ec59007_541_1_487) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_76 d) :=
  ec59007_541_1_121 ec59007_541_1_487

private theorem ec59007_541_1_496 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 ec59007_541_1_487 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_541_1_76 ec59007_541_1_487) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_76 d) :=
  ec59007_541_1_107 ec59007_541_1_487

private theorem ec59007_541_1_497 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 ec59007_541_1_487 ec59007_541_1_76 ec59007_541_1_487 :=
  ec59007_541_1_128 ec59007_541_1_487

private theorem ec59007_541_1_499 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 ec59007_541_1_487 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 ec59007_541_1_487 d t :=
  ec59007_541_1_119 ec59007_541_1_487

private theorem ec59007_541_1_500 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_498 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_498 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_541_1_498

private theorem ec59007_541_1_501 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_498 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_498 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_541_1_498

private theorem ec59007_541_1_503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 (ec59007_541_1_488 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_541_1_76 (ec59007_541_1_488 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_76 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_121 (ec59007_541_1_488 p)

private theorem ec59007_541_1_505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 (ec59007_541_1_488 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_541_1_76 (ec59007_541_1_488 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_76 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_107 (ec59007_541_1_488 p)

private theorem ec59007_541_1_506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 (ec59007_541_1_488 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 (ec59007_541_1_488 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_119 (ec59007_541_1_488 p)

private theorem ec59007_541_1_508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 (ec59007_541_1_488 p) ec59007_541_1_76 (ec59007_541_1_488 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_128 (ec59007_541_1_488 p)

private theorem ec59007_541_1_509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_507 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_507 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_541_1_507 p)

private theorem ec59007_541_1_510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_507 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_507 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_541_1_507 p)

private theorem ec59007_541_1_539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_112 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p)

private theorem ec59007_541_1_541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_112 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p)

private theorem ec59007_541_1_542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p) ec59007_541_1_112 (ec59007_541_1_515 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p)

private theorem ec59007_541_1_543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p)

private theorem ec59007_541_1_544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_538 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_538 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_541_1_538 p)

private theorem ec59007_541_1_545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_541_1_538 p)

private theorem ec59007_541_1_546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_538 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_538 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_541_1_538 p)

private theorem ec59007_541_1_547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_538 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_538 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_541_1_538 p)

private theorem ec59007_541_1_550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_541_1_538 p)

private theorem ec59007_541_1_565 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 ec59007_541_1_37 ec59007_541_1_240 :=
  ec59007_541_1_369 ec59007_541_1_37 ec59007_541_1_26 ec59007_541_1_240 ec59007_541_1_375

private theorem ec59007_541_1_577 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_541_1_45 ec59007_541_1_354 ec59007_541_1_22 ec59007_541_1_148 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec59007_541_1_45 ec59007_541_1_354 ec59007_541_1_22 ec59007_541_1_245 ec59007_541_1_148 ec59007_541_1_392

private theorem ec59007_541_1_589 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 ec59007_541_1_74 ec59007_541_1_308 :=
  ec59007_541_1_435 ec59007_541_1_74 ec59007_541_1_25 ec59007_541_1_308 ec59007_541_1_438

private theorem ec59007_541_1_592 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 ec59007_541_1_39 ec59007_541_1_358 :=
  ec59007_541_1_453 ec59007_541_1_39 ec59007_541_1_25 ec59007_541_1_358 ec59007_541_1_455

private theorem ec59007_541_1_593 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 ec59007_541_1_42 ec59007_541_1_239 :=
  ec59007_541_1_449 ec59007_541_1_42 ec59007_541_1_245 ec59007_541_1_239 ec59007_541_1_450

private theorem ec59007_541_1_594 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 ec59007_541_1_18 ec59007_541_1_160 :=
  ec59007_541_1_369 ec59007_541_1_18 ec59007_541_1_27 ec59007_541_1_160 ec59007_541_1_565

private theorem ec59007_541_1_596 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_541_1_48 ec59007_541_1_420 ec59007_541_1_2 ec59007_541_1_153 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec59007_541_1_48 ec59007_541_1_420 ec59007_541_1_2 ec59007_541_1_348 ec59007_541_1_153 ec59007_541_1_470

private theorem ec59007_541_1_598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p) ec59007_541_1_38 (ec59007_541_1_371 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_481 p ec59007_541_1_38 (ec59007_541_1_65 p) (ec59007_541_1_371 p) (ec59007_541_1_480 p)

private theorem ec59007_541_1_609 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 ec59007_541_1_487 ec59007_541_1_50 ec59007_541_1_243 :=
  ec59007_541_1_499 ec59007_541_1_50 ec59007_541_1_361 ec59007_541_1_243 ec59007_541_1_497

private theorem ec59007_541_1_610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 (ec59007_541_1_488 p) ec59007_541_1_50 (ec59007_541_1_257 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_506 p ec59007_541_1_50 ec59007_541_1_361 (ec59007_541_1_257 p) (ec59007_541_1_508 p)

private theorem ec59007_541_1_613 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 ec59007_541_1_20 ec59007_541_1_125 :=
  ec59007_541_1_449 ec59007_541_1_20 ec59007_541_1_52 ec59007_541_1_125 ec59007_541_1_593

private theorem ec59007_541_1_614 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 ec59007_541_1_40 ec59007_541_1_242 :=
  ec59007_541_1_435 ec59007_541_1_40 ec59007_541_1_26 ec59007_541_1_242 ec59007_541_1_589

private theorem ec59007_541_1_616 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 ec59007_541_1_0 ec59007_541_1_163 :=
  ec59007_541_1_453 ec59007_541_1_0 ec59007_541_1_245 ec59007_541_1_163 ec59007_541_1_592

private theorem ec59007_541_1_620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p) ec59007_541_1_75 ec59007_541_1_421 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_543 p ec59007_541_1_75 (ec59007_541_1_269 p) ec59007_541_1_421 (ec59007_541_1_542 p)

private theorem ec59007_541_1_622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p) ec59007_541_1_8 ec59007_541_1_164 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_481 p ec59007_541_1_8 (ec59007_541_1_269 p) ec59007_541_1_164 (ec59007_541_1_598 p)

private theorem ec59007_541_1_623 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 ec59007_541_1_487 ec59007_541_1_12 ec59007_541_1_143 :=
  ec59007_541_1_499 ec59007_541_1_12 ec59007_541_1_28 ec59007_541_1_143 ec59007_541_1_609

private theorem ec59007_541_1_624 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 ec59007_541_1_7 ec59007_541_1_140 :=
  ec59007_541_1_435 ec59007_541_1_7 ec59007_541_1_28 ec59007_541_1_140 ec59007_541_1_614

private theorem ec59007_541_1_625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_541_1_76 (ec59007_541_1_488 p) ec59007_541_1_12 ec59007_541_1_143 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_506 p ec59007_541_1_12 (ec59007_541_1_65 p) ec59007_541_1_143 (ec59007_541_1_610 p)

private theorem ec59007_541_1_629 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_541_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_122 (nat_lit 1)) :=
  ec59007_541_1_439 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_541_1_624

private theorem ec59007_541_1_635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p) ec59007_541_1_35 ec59007_541_1_267 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_543 p ec59007_541_1_35 ec59007_541_1_245 ec59007_541_1_267 (ec59007_541_1_620 p)

private theorem ec59007_541_1_643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_297 (ec59007_541_1_640 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)

private theorem ec59007_541_1_644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1812300694339616188729943654400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1812300694339616188729943654400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_297 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)

private theorem ec59007_541_1_645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1812300694339616188729943654400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1812300694339616188729943654400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)

private theorem ec59007_541_1_647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1812300694339616188729943654400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1812300694339616188729943654400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1812300694339616188729943654400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_297 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)

private theorem ec59007_541_1_648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_541_1_646 p)

private theorem ec59007_541_1_649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_541_1_646 p)

private theorem ec59007_541_1_650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_541_1_646 p)

private theorem ec59007_541_1_651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_541_1_646 p)

private theorem ec59007_541_1_652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_541_1_646 p)

private theorem ec59007_541_1_653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_541_1_646 p)

private theorem ec59007_541_1_654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_541_1_646 p)

private theorem ec59007_541_1_655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_541_1_646 p)

private theorem ec59007_541_1_656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_541_1_646 p)

private theorem ec59007_541_1_657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p) ec59007_541_1_23 ec59007_541_1_152 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_543 p ec59007_541_1_23 ec59007_541_1_83 ec59007_541_1_152 (ec59007_541_1_635 p)

private theorem ec59007_541_1_658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) ec59007_541_1_52 ec59007_541_1_311 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_541_1_52) (Nat.mul n ec59007_541_1_311) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_650 p ec59007_541_1_52 ec59007_541_1_311

private theorem ec59007_541_1_664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p)) ec59007_541_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_112 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_539 p (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec59007_541_1_657 p)

private theorem ec59007_541_1_666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)

private theorem ec59007_541_1_667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)

private theorem ec59007_541_1_668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_307 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)

private theorem ec59007_541_1_670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_307 (ec59007_541_1_665 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)

private theorem ec59007_541_1_671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_541_1_669 p)

private theorem ec59007_541_1_672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_541_1_669 p)

private theorem ec59007_541_1_673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_541_1_669 p)

private theorem ec59007_541_1_674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_541_1_669 p)

private theorem ec59007_541_1_675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_541_1_669 p)

private theorem ec59007_541_1_676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_541_1_669 p)

private theorem ec59007_541_1_677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_541_1_669 p)

private theorem ec59007_541_1_678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_541_1_669 p)

private theorem ec59007_541_1_679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_541_1_669 p)

private theorem ec59007_541_1_680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) ec59007_541_1_52 ec59007_541_1_321 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_541_1_52) (Nat.mul n ec59007_541_1_321) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_674 p ec59007_541_1_52 ec59007_541_1_321

private theorem ec59007_541_1_683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_287 (ec59007_541_1_636 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_287 (ec59007_541_1_93 p) (ec59007_541_1_636 p) (ec59007_541_1_643 p)

private theorem ec59007_541_1_684 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_541_1_348 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec59007_541_1_48 ec59007_541_1_420 (Nat.add ec59007_541_1_173 ec59007_541_1_229) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_541_1_348 (nat_lit 0) (ec59007_541_1_63 ec59007_541_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_541_1_467) (ec59007_541_1_471 ec59007_541_1_2 ec59007_541_1_348 ec59007_541_1_153 ec59007_541_1_470) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_467 ec59007_541_1_173 ec59007_541_1_229 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_541_1_467 ec59007_541_1_116 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_467 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_541_1_52 (nat_lit 0) ec59007_541_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_541_1_467) (ec59007_541_1_469 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_541_1_596) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_541_1_467 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec59007_541_1_52) ec59007_541_1_348 ec59007_541_1_113 ec59007_541_1_123 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_541_1_467 ec59007_541_1_52 ec59007_541_1_72 (nat_lit 10000000000) (ec59007_541_1_471 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_541_1_596)) (ec59007_541_1_469 ec59007_541_1_2 ec59007_541_1_348 ec59007_541_1_153 ec59007_541_1_470) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec59007_541_1_348 ec59007_541_1_52 Bool.false (nat_lit 10000000000) (nat_lit 0) ec59007_541_1_299)))

private theorem ec59007_541_1_685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_541_1_46 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_541_1_348 (ec59007_541_1_46 p) ec59007_541_1_684 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec59007_541_1_686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_296 (ec59007_541_1_663 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_296 ec59007_541_1_25 (ec59007_541_1_663 p) (ec59007_541_1_670 p)

private theorem ec59007_541_1_687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_275 (ec59007_541_1_634 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_275 (ec59007_541_1_44 p) (ec59007_541_1_634 p) (ec59007_541_1_683 p)

private theorem ec59007_541_1_688 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_261 (ec59007_541_1_628 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_261 (ec59007_541_1_248 p) (ec59007_541_1_628 p) (ec59007_541_1_687 p)

private theorem ec59007_541_1_689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)) (ec59007_541_1_248 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_297 ec59007_541_1_261) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_647 p ec59007_541_1_261 (ec59007_541_1_248 p) (ec59007_541_1_628 p) (ec59007_541_1_687 p)

private theorem ec59007_541_1_690 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_283 (ec59007_541_1_661 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_283 (ec59007_541_1_29 p) (ec59007_541_1_661 p) (ec59007_541_1_686 p)

private theorem ec59007_541_1_691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_246 (ec59007_541_1_626 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_246 (ec59007_541_1_251 p) (ec59007_541_1_626 p) (ec59007_541_1_688 p)

private theorem ec59007_541_1_692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_278 (ec59007_541_1_659 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_278 (ec59007_541_1_250 p) (ec59007_541_1_659 p) (ec59007_541_1_690 p)

private theorem ec59007_541_1_693 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (ec59007_541_1_250 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307 ec59007_541_1_278) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_666 p ec59007_541_1_278 (ec59007_541_1_250 p) (ec59007_541_1_659 p) (ec59007_541_1_690 p)

private theorem ec59007_541_1_694 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_233 (ec59007_541_1_619 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_233 (ec59007_541_1_273 p) (ec59007_541_1_619 p) (ec59007_541_1_691 p)

private theorem ec59007_541_1_695 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_227 (ec59007_541_1_612 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_227 (ec59007_541_1_268 p) (ec59007_541_1_612 p) (ec59007_541_1_694 p)

private theorem ec59007_541_1_696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_258 (ec59007_541_1_642 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_258 (ec59007_541_1_276 p) (ec59007_541_1_642 p) (ec59007_541_1_692 p)

private theorem ec59007_541_1_697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_201 (ec59007_541_1_604 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_201 (ec59007_541_1_71 p) (ec59007_541_1_604 p) (ec59007_541_1_695 p)

private theorem ec59007_541_1_698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)) (ec59007_541_1_71 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_297 ec59007_541_1_201) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_647 p ec59007_541_1_201 (ec59007_541_1_71 p) (ec59007_541_1_604 p) (ec59007_541_1_695 p)

private theorem ec59007_541_1_699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_244 (ec59007_541_1_639 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_244 (ec59007_541_1_248 p) (ec59007_541_1_639 p) (ec59007_541_1_696 p)

private theorem ec59007_541_1_700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_180 (ec59007_541_1_595 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_180 (ec59007_541_1_271 p) (ec59007_541_1_595 p) (ec59007_541_1_697 p)

private theorem ec59007_541_1_701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_141 (ec59007_541_1_580 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_141 (ec59007_541_1_270 p) (ec59007_541_1_580 p) (ec59007_541_1_700 p)

private theorem ec59007_541_1_702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_238 (ec59007_541_1_633 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_238 (ec59007_541_1_273 p) (ec59007_541_1_633 p) (ec59007_541_1_699 p)

private theorem ec59007_541_1_703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_117 (ec59007_541_1_570 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_117 (ec59007_541_1_65 p) (ec59007_541_1_570 p) (ec59007_541_1_701 p)

private theorem ec59007_541_1_704 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_79 (ec59007_541_1_512 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_79 (ec59007_541_1_269 p) (ec59007_541_1_512 p) (ec59007_541_1_703 p)

private theorem ec59007_541_1_705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_226 (ec59007_541_1_627 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_226 (ec59007_541_1_473 p) (ec59007_541_1_627 p) (ec59007_541_1_702 p)

private theorem ec59007_541_1_706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_33 ec59007_541_1_359 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_33 (ec59007_541_1_336 p) ec59007_541_1_359 (ec59007_541_1_704 p)

private theorem ec59007_541_1_707 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 2457599)) ec59007_541_1_556) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_556 Bool.false (nat_lit 2457599) (ec59007_541_1_648 p (ec59007_541_1_93 p) (ec59007_541_1_271 p) ec59007_541_1_456 ec59007_541_1_388 (ec59007_541_1_644 p ec59007_541_1_287 (ec59007_541_1_93 p) (ec59007_541_1_636 p) (ec59007_541_1_643 p)) (ec59007_541_1_647 p ec59007_541_1_180 (ec59007_541_1_271 p) (ec59007_541_1_595 p) (ec59007_541_1_697 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_541_1_64 p) (ec59007_541_1_249 p) (ec59007_541_1_300 p)))

private theorem ec59007_541_1_708 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_541_1_276 p) (ec59007_541_1_29 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_433 ec59007_541_1_468) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_679 p (ec59007_541_1_276 p) (ec59007_541_1_29 p) ec59007_541_1_433 ec59007_541_1_468 (ec59007_541_1_668 p ec59007_541_1_258 (ec59007_541_1_276 p) (ec59007_541_1_642 p) (ec59007_541_1_692 p)) (ec59007_541_1_666 p ec59007_541_1_283 (ec59007_541_1_29 p) (ec59007_541_1_661 p) (ec59007_541_1_686 p))

private theorem ec59007_541_1_709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_433 ec59007_541_1_468) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_708 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_541_1_262 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_541_1_24 p) (ec59007_541_1_266 p))

private theorem ec59007_541_1_710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (ec59007_541_1_340 p) ec59007_541_1_363 → @Eq Real (ec59007_541_1_473 p) (ec59007_541_1_340 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_415 ec59007_541_1_363) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_676 p (ec59007_541_1_473 p) (ec59007_541_1_340 p) ec59007_541_1_415 ec59007_541_1_363 (ec59007_541_1_668 p ec59007_541_1_226 (ec59007_541_1_473 p) (ec59007_541_1_627 p) (ec59007_541_1_702 p))

private theorem ec59007_541_1_711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_541_1_245) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_297 ec59007_541_1_11) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_644 p ec59007_541_1_11 ec59007_541_1_245 ec59007_541_1_166 (ec59007_541_1_706 p)

private theorem ec59007_541_1_712 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) ec59007_541_1_11 ec59007_541_1_166 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_645 p ec59007_541_1_11 ec59007_541_1_245 ec59007_541_1_166 (ec59007_541_1_706 p)

private theorem ec59007_541_1_713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)) ec59007_541_1_245 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_297 ec59007_541_1_11) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_647 p ec59007_541_1_11 ec59007_541_1_245 ec59007_541_1_166 (ec59007_541_1_706 p)

private theorem ec59007_541_1_714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (ec59007_541_1_478 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307 ec59007_541_1_211) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_666 p ec59007_541_1_211 (ec59007_541_1_478 p) (ec59007_541_1_617 p) (ec59007_541_1_705 p)

private theorem ec59007_541_1_715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_541_1_478 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_307 ec59007_541_1_211) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_668 p ec59007_541_1_211 (ec59007_541_1_478 p) (ec59007_541_1_617 p) (ec59007_541_1_705 p)

private theorem ec59007_541_1_716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_211 (ec59007_541_1_617 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_211 (ec59007_541_1_478 p) (ec59007_541_1_617 p) (ec59007_541_1_705 p)

private theorem ec59007_541_1_717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) ec59007_541_1_256 ec59007_541_1_339 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_336 p) ec59007_541_1_256) (Nat.add ec59007_541_1_345 ec59007_541_1_339) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_656 p (ec59007_541_1_336 p) ec59007_541_1_256 ec59007_541_1_345 ec59007_541_1_339 (ec59007_541_1_647 p ec59007_541_1_33 (ec59007_541_1_336 p) ec59007_541_1_359 (ec59007_541_1_704 p))

private theorem ec59007_541_1_718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_248 p) ec59007_541_1_97) ec59007_541_1_518 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_541_1_269 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_248 p) ec59007_541_1_97) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_368 ec59007_541_1_518) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_655 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_541_1_269 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_248 p) ec59007_541_1_97) ec59007_541_1_368 ec59007_541_1_518 (ec59007_541_1_649 p (ec59007_541_1_269 p) ec59007_541_1_356 (nat_lit 65536) (ec59007_541_1_644 p ec59007_541_1_79 (ec59007_541_1_269 p) (ec59007_541_1_512 p) (ec59007_541_1_703 p)))

private theorem ec59007_541_1_719 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_251 p) (ec59007_541_1_93 p)) ec59007_541_1_564 → @Eq Real (ec59007_541_1_336 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_251 p) (ec59007_541_1_93 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_338 ec59007_541_1_564) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_648 p (ec59007_541_1_336 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_251 p) (ec59007_541_1_93 p)) ec59007_541_1_338 ec59007_541_1_564 (ec59007_541_1_644 p ec59007_541_1_33 (ec59007_541_1_336 p) ec59007_541_1_359 (ec59007_541_1_704 p))

private theorem ec59007_541_1_720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_561 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_559 ec59007_541_1_561) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_559 ec59007_541_1_561 Bool.false Bool.false (ec59007_541_1_707 p)

private theorem ec59007_541_1_721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)) ec59007_541_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_297 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_647 p (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1812300694339616188729943654400)) (ec59007_541_1_712 p)

private theorem ec59007_541_1_722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_541_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_297 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_644 p (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1812300694339616188729943654400)) (ec59007_541_1_712 p)

private theorem ec59007_541_1_723 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec59007_541_1_245) (Nat.mul (nat_lit 8) ec59007_541_1_325) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_650 p ec59007_541_1_245 ec59007_541_1_325 (nat_lit 8) (ec59007_541_1_713 p)

private theorem ec59007_541_1_724 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_541_1_245)) (Nat.mul (nat_lit 100) ec59007_541_1_326) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_649 p ec59007_541_1_245 ec59007_541_1_326 (nat_lit 100) (ec59007_541_1_711 p)

private theorem ec59007_541_1_725 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 1599)) ec59007_541_1_573) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_573 Bool.false (nat_lit 1599) (ec59007_541_1_709 p)

private theorem ec59007_541_1_726 :
    @LT.lt Real Real.instLT ec59007_541_1_95 ec59007_541_1_58 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 (Nat.add ec59007_541_1_349 ec59007_541_1_519) ec59007_541_1_95 ec59007_541_1_58 (Nat.mul (nat_lit 5865) ec59007_541_1_138) (Nat.mul (nat_lit 256) ec59007_541_1_189) (ec59007_541_1_444 ec59007_541_1_52 ec59007_541_1_138 (nat_lit 5865) (ec59007_541_1_431 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_541_1_624)) (ec59007_541_1_443 ec59007_541_1_28 ec59007_541_1_189 (nat_lit 256) (ec59007_541_1_439 ec59007_541_1_7 ec59007_541_1_28 ec59007_541_1_140 ec59007_541_1_614)) (nat_lit 499) ((by decide +kernel)) (ec59007_541_1_440 ec59007_541_1_349 ec59007_541_1_519 Bool.true Bool.true (ec59007_541_1_441 ec59007_541_1_319 Bool.true (nat_lit 12799) (ec59007_541_1_442 ec59007_541_1_85 ec59007_541_1_57 ec59007_541_1_187 ec59007_541_1_234 (ec59007_541_1_493 (nat_lit 69) ec59007_541_1_629) (ec59007_541_1_444 ec59007_541_1_25 ec59007_541_1_223 (nat_lit 100) (ec59007_541_1_431 ec59007_541_1_74 ec59007_541_1_25 ec59007_541_1_308 ec59007_541_1_438)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 (Nat.add ec59007_541_1_274 ec59007_541_1_293) ec59007_541_1_85 ec59007_541_1_57 (Nat.mul (nat_lit 69) ec59007_541_1_120) (Nat.mul (nat_lit 100) ec59007_541_1_181) (ec59007_541_1_462 ec59007_541_1_52 ec59007_541_1_120 (nat_lit 69) (ec59007_541_1_452 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_541_1_616)) (ec59007_541_1_464 ec59007_541_1_25 ec59007_541_1_181 (nat_lit 100) (ec59007_541_1_447 ec59007_541_1_39 ec59007_541_1_25 ec59007_541_1_358 ec59007_541_1_455)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_460 ec59007_541_1_274 ec59007_541_1_293 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_460 ec59007_541_1_85 ec59007_541_1_254 ec59007_541_1_162 ec59007_541_1_194 (ec59007_541_1_464 ec59007_541_1_52 ec59007_541_1_124 (nat_lit 69) (ec59007_541_1_447 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_541_1_616)) (ec59007_541_1_462 ec59007_541_1_245 ec59007_541_1_159 (nat_lit 100) (ec59007_541_1_452 ec59007_541_1_0 ec59007_541_1_245 ec59007_541_1_163 ec59007_541_1_592)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_541_1_460 ec59007_541_1_281 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_541_1_460 ec59007_541_1_245 ec59007_541_1_25 ec59007_541_1_156 ec59007_541_1_192 (ec59007_541_1_447 ec59007_541_1_0 ec59007_541_1_245 ec59007_541_1_163 ec59007_541_1_592) (ec59007_541_1_452 ec59007_541_1_39 ec59007_541_1_25 ec59007_541_1_358 ec59007_541_1_455) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec59007_541_1_440 ec59007_541_1_332 ec59007_541_1_422 Bool.true Bool.false (ec59007_541_1_441 ec59007_541_1_309 Bool.true (nat_lit 99) (ec59007_541_1_442 ec59007_541_1_96 ec59007_541_1_62 ec59007_541_1_199 ec59007_541_1_221 (ec59007_541_1_493 (nat_lit 20493) ec59007_541_1_629) (ec59007_541_1_444 ec59007_541_1_26 ec59007_541_1_210 (nat_lit 1280) (ec59007_541_1_431 ec59007_541_1_40 ec59007_541_1_26 ec59007_541_1_242 ec59007_541_1_589)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 (Nat.add ec59007_541_1_294 ec59007_541_1_301) ec59007_541_1_96 ec59007_541_1_62 (Nat.mul (nat_lit 20493) ec59007_541_1_105) (Nat.mul (nat_lit 1280) ec59007_541_1_198) (ec59007_541_1_381 ec59007_541_1_52 ec59007_541_1_105 (nat_lit 20493) (ec59007_541_1_374 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_541_1_594)) (ec59007_541_1_382 ec59007_541_1_26 ec59007_541_1_198 (nat_lit 1280) (ec59007_541_1_372 ec59007_541_1_37 ec59007_541_1_26 ec59007_541_1_240 ec59007_541_1_375)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_370 ec59007_541_1_294 ec59007_541_1_301 Bool.true Bool.false (ec59007_541_1_379 ec59007_541_1_279 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_370 ec59007_541_1_96 ec59007_541_1_53 ec59007_541_1_147 ec59007_541_1_197 (ec59007_541_1_382 ec59007_541_1_52 ec59007_541_1_108 (nat_lit 20493) (ec59007_541_1_372 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_541_1_594)) (ec59007_541_1_381 ec59007_541_1_27 ec59007_541_1_151 (nat_lit 12800) (ec59007_541_1_374 ec59007_541_1_18 ec59007_541_1_27 ec59007_541_1_160 ec59007_541_1_565)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 (Nat.add ec59007_541_1_317 ec59007_541_1_304) ec59007_541_1_96 ec59007_541_1_53 (Nat.mul (nat_lit 20493) ec59007_541_1_157) (Nat.mul (nat_lit 12800) ec59007_541_1_130) (ec59007_541_1_466 ec59007_541_1_52 ec59007_541_1_157 (nat_lit 20493) (ec59007_541_1_448 ec59007_541_1_20 ec59007_541_1_52 ec59007_541_1_125 ec59007_541_1_593)) (ec59007_541_1_465 ec59007_541_1_27 ec59007_541_1_130 (nat_lit 12800) (ec59007_541_1_458 (nat_lit 1) ec59007_541_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_541_1_613)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_461 ec59007_541_1_317 ec59007_541_1_304 Bool.true Bool.false (ec59007_541_1_463 ec59007_541_1_298 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_461 ec59007_541_1_85 ec59007_541_1_254 ec59007_541_1_188 ec59007_541_1_202 (ec59007_541_1_465 ec59007_541_1_52 ec59007_541_1_165 (nat_lit 69) (ec59007_541_1_458 ec59007_541_1_20 ec59007_541_1_52 ec59007_541_1_125 ec59007_541_1_593)) (ec59007_541_1_466 ec59007_541_1_245 ec59007_541_1_176 (nat_lit 100) (ec59007_541_1_448 ec59007_541_1_42 ec59007_541_1_245 ec59007_541_1_239 ec59007_541_1_450)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec59007_541_1_463 ec59007_541_1_284 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_541_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec59007_541_1_245) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_541_1_27) ec59007_541_1_205 ec59007_541_1_145 (ec59007_541_1_465 ec59007_541_1_245 ec59007_541_1_191 (nat_lit 594) (ec59007_541_1_458 ec59007_541_1_42 ec59007_541_1_245 ec59007_541_1_239 ec59007_541_1_450)) (ec59007_541_1_466 ec59007_541_1_27 ec59007_541_1_126 (nat_lit 256) (ec59007_541_1_448 (nat_lit 1) ec59007_541_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_541_1_613)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)))))) (ec59007_541_1_379 ec59007_541_1_285 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_541_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_541_1_27) ec59007_541_1_26 ec59007_541_1_186 ec59007_541_1_184 (ec59007_541_1_382 ec59007_541_1_27 ec59007_541_1_169 (nat_lit 10) (ec59007_541_1_372 ec59007_541_1_18 ec59007_541_1_27 ec59007_541_1_160 ec59007_541_1_565)) (ec59007_541_1_374 ec59007_541_1_37 ec59007_541_1_26 ec59007_541_1_240 ec59007_541_1_375) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))))))))) (ec59007_541_1_441 ec59007_541_1_412 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_541_1_60 ec59007_541_1_26) ec59007_541_1_28 ec59007_541_1_344 ec59007_541_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec59007_541_1_437 ec59007_541_1_60 ec59007_541_1_26 ec59007_541_1_232 ec59007_541_1_206 (ec59007_541_1_443 ec59007_541_1_25 ec59007_541_1_220 (nat_lit 10) (ec59007_541_1_439 ec59007_541_1_74 ec59007_541_1_25 ec59007_541_1_308 ec59007_541_1_438)) (ec59007_541_1_439 ec59007_541_1_40 ec59007_541_1_26 ec59007_541_1_242 ec59007_541_1_589)) (ec59007_541_1_431 ec59007_541_1_7 ec59007_541_1_28 ec59007_541_1_140 ec59007_541_1_614) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))))))

private theorem ec59007_541_1_727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) ec59007_541_1_25 ec59007_541_1_476 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) (Nat.add ec59007_541_1_407 ec59007_541_1_476) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_678 p (ec59007_541_1_478 p) ec59007_541_1_25 ec59007_541_1_407 ec59007_541_1_476 (ec59007_541_1_714 p)

private theorem ec59007_541_1_728 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (ec59007_541_1_473 p) ec59007_541_1_414 → @Eq Real (ec59007_541_1_478 p) (ec59007_541_1_473 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_406 ec59007_541_1_414) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_676 p (ec59007_541_1_478 p) (ec59007_541_1_473 p) ec59007_541_1_406 ec59007_541_1_414 (ec59007_541_1_715 p)

private theorem ec59007_541_1_729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_193 (ec59007_541_1_588 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_193 (ec59007_541_1_521 p) (ec59007_541_1_588 p) (ec59007_541_1_716 p)

private theorem ec59007_541_1_730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (ec59007_541_1_521 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307 ec59007_541_1_193) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_666 p ec59007_541_1_193 (ec59007_541_1_521 p) (ec59007_541_1_588 p) (ec59007_541_1_716 p)

private theorem ec59007_541_1_731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_541_1_521 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_307 ec59007_541_1_193) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_668 p ec59007_541_1_193 (ec59007_541_1_521 p) (ec59007_541_1_588 p) (ec59007_541_1_716 p)

private theorem ec59007_541_1_732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec59007_541_1_52) (Nat.mul (nat_lit 70) ec59007_541_1_311) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_658 p (nat_lit 70) (ec59007_541_1_721 p)

private theorem ec59007_541_1_733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec59007_541_1_52) (Nat.mul (nat_lit 1048576) ec59007_541_1_311) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_658 p (nat_lit 1048576) (ec59007_541_1_721 p)

private theorem ec59007_541_1_734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec59007_541_1_52)) (Nat.mul (nat_lit 18446744073709551616) ec59007_541_1_312) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_649 p ec59007_541_1_52 ec59007_541_1_312 (nat_lit 18446744073709551616) (ec59007_541_1_722 p)

private theorem ec59007_541_1_735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_276 p) (ec59007_541_1_250 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_459 ec59007_541_1_436) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_671 p (ec59007_541_1_250 p) (ec59007_541_1_276 p) ec59007_541_1_459 ec59007_541_1_436 (ec59007_541_1_668 p ec59007_541_1_278 (ec59007_541_1_250 p) (ec59007_541_1_659 p) (ec59007_541_1_690 p)) (ec59007_541_1_666 p ec59007_541_1_258 (ec59007_541_1_276 p) (ec59007_541_1_642 p) (ec59007_541_1_692 p))

private theorem ec59007_541_1_736 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_459 ec59007_541_1_436) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_735 p (ec59007_541_1_255 p).2

private theorem ec59007_541_1_737 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) ec59007_541_1_98 ec59007_541_1_328 → @LT.lt Real Real.instLT ec59007_541_1_254 ec59007_541_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_341 ec59007_541_1_328) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_655 p ec59007_541_1_254 ec59007_541_1_98 ec59007_541_1_341 ec59007_541_1_328 (ec59007_541_1_724 p)

private theorem ec59007_541_1_738 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_44 p) (ec59007_541_1_65 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_432 ec59007_541_1_362) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_648 p (ec59007_541_1_44 p) (ec59007_541_1_65 p) ec59007_541_1_432 ec59007_541_1_362 (ec59007_541_1_644 p ec59007_541_1_275 (ec59007_541_1_44 p) (ec59007_541_1_634 p) (ec59007_541_1_683 p)) (ec59007_541_1_647 p ec59007_541_1_117 (ec59007_541_1_65 p) (ec59007_541_1_570 p) (ec59007_541_1_701 p))

private theorem ec59007_541_1_739 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_432 ec59007_541_1_362) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_738 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_541_1_4 p) (ec59007_541_1_46 p) (ec59007_541_1_54 p))

private theorem ec59007_541_1_740 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_541_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add (nat_lit 0) ec59007_541_1_311) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_655 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_541_1_52 (nat_lit 0) ec59007_541_1_311 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_541_1_646 p)) (ec59007_541_1_721 p)

private theorem ec59007_541_1_741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add (nat_lit 0) ec59007_541_1_311) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_740 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec59007_541_1_742 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_584 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_576 ec59007_541_1_584) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_576 ec59007_541_1_584 Bool.false Bool.true (ec59007_541_1_725 p)

private theorem ec59007_541_1_743 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_498 (Nat.add ec59007_541_1_142 ec59007_541_1_196) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_498 ec59007_541_1_95 ec59007_541_1_58 ec59007_541_1_142 ec59007_541_1_196 (ec59007_541_1_500 ec59007_541_1_52 ec59007_541_1_118 (nat_lit 5865) (ec59007_541_1_496 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec59007_541_1_623)) (ec59007_541_1_501 ec59007_541_1_28 ec59007_541_1_155 (nat_lit 256) (ec59007_541_1_495 ec59007_541_1_12 ec59007_541_1_28 ec59007_541_1_143 ec59007_541_1_609)) ec59007_541_1_726

private theorem ec59007_541_1_744 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (ec59007_541_1_248 p) ec59007_541_1_426 → @LT.lt Real Real.instLT ec59007_541_1_82 (ec59007_541_1_248 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_330 ec59007_541_1_426) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_655 p ec59007_541_1_82 (ec59007_541_1_248 p) ec59007_541_1_330 ec59007_541_1_426 (ec59007_541_1_734 p)

private theorem ec59007_541_1_745 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_498 ec59007_541_1_295 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_498 (Nat.add ec59007_541_1_280 ec59007_541_1_295) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_498 ec59007_541_1_280 ec59007_541_1_295 Bool.true Bool.false ec59007_541_1_743

private theorem ec59007_541_1_746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_139 (ec59007_541_1_579 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_139 (ec59007_541_1_92 p) (ec59007_541_1_579 p) (ec59007_541_1_729 p)

private theorem ec59007_541_1_747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_541_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_307 ec59007_541_1_139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_668 p ec59007_541_1_139 (ec59007_541_1_92 p) (ec59007_541_1_579 p) (ec59007_541_1_729 p)

private theorem ec59007_541_1_748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (ec59007_541_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307 ec59007_541_1_139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_666 p ec59007_541_1_139 (ec59007_541_1_92 p) (ec59007_541_1_579 p) (ec59007_541_1_729 p)

private theorem ec59007_541_1_749 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_541_1_273 p) (ec59007_541_1_71 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_413 ec59007_541_1_401) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_654 p (ec59007_541_1_273 p) (ec59007_541_1_71 p) ec59007_541_1_413 ec59007_541_1_401 (ec59007_541_1_644 p ec59007_541_1_233 (ec59007_541_1_273 p) (ec59007_541_1_619 p) (ec59007_541_1_691 p)) (ec59007_541_1_698 p)

private theorem ec59007_541_1_750 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 491519999)) ec59007_541_1_537) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_537 Bool.false (nat_lit 491519999) (ec59007_541_1_739 p)

private theorem ec59007_541_1_751 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 1599)) ec59007_541_1_572) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_572 Bool.false (nat_lit 1599) (ec59007_541_1_736 p)

private theorem ec59007_541_1_752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_413 ec59007_541_1_401) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_749 p (ec59007_541_1_445 p)

private theorem ec59007_541_1_753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) ec59007_541_1_566 → @Eq Real (ec59007_541_1_521 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_396 ec59007_541_1_566) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_676 p (ec59007_541_1_521 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) ec59007_541_1_396 ec59007_541_1_566 (ec59007_541_1_731 p)

private theorem ec59007_541_1_754 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 453075173584904047107728343039)) ec59007_541_1_324) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_324 Bool.true (nat_lit 453075173584904047107728343039) (ec59007_541_1_741 p)

private theorem ec59007_541_1_755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 24561254399)) ec59007_541_1_535) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_535 Bool.false (nat_lit 24561254399) (ec59007_541_1_752 p)

private theorem ec59007_541_1_756 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_498 (Nat.add ec59007_541_1_280 ec59007_541_1_295) (Bool.or Bool.true Bool.false) :=
  ec59007_541_1_745 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_541_1_498 ec59007_541_1_272 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_541_1_498 ec59007_541_1_28 ec59007_541_1_361 ec59007_541_1_154 ec59007_541_1_195 (ec59007_541_1_496 ec59007_541_1_12 ec59007_541_1_28 ec59007_541_1_143 ec59007_541_1_609) (ec59007_541_1_495 ec59007_541_1_50 ec59007_541_1_361 ec59007_541_1_243 ec59007_541_1_497) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec59007_541_1_348 Bool.false (nat_lit 10000000000) (nat_lit 1) ec59007_541_1_299)))

private theorem ec59007_541_1_757 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_131 (ec59007_541_1_568 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_131 (ec59007_541_1_71 p) (ec59007_541_1_568 p) (ec59007_541_1_746 p)

private theorem ec59007_541_1_758 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_541_1_71 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_307 ec59007_541_1_131) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_668 p ec59007_541_1_131 (ec59007_541_1_71 p) (ec59007_541_1_568 p) (ec59007_541_1_746 p)

private theorem ec59007_541_1_759 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (ec59007_541_1_71 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307 ec59007_541_1_131) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_666 p ec59007_541_1_131 (ec59007_541_1_71 p) (ec59007_541_1_568 p) (ec59007_541_1_746 p)

private theorem ec59007_541_1_760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (ec59007_541_1_521 p) ec59007_541_1_399 → @LE.le Real Real.instLE (ec59007_541_1_92 p) (ec59007_541_1_521 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_389 ec59007_541_1_399) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_679 p (ec59007_541_1_92 p) (ec59007_541_1_521 p) ec59007_541_1_389 ec59007_541_1_399 (ec59007_541_1_747 p)

private theorem ec59007_541_1_761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_551 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_347 ec59007_541_1_551) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_347 ec59007_541_1_551 Bool.true Bool.false (ec59007_541_1_754 p)

private theorem ec59007_541_1_762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_517 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_574 ec59007_541_1_517) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_574 ec59007_541_1_517 Bool.false Bool.false (ec59007_541_1_751 p)

private theorem ec59007_541_1_763 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) (Nat.add ec59007_541_1_407 ec59007_541_1_476) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_727 p (ec59007_541_1_666 p ec59007_541_1_296 ec59007_541_1_25 (ec59007_541_1_663 p) (ec59007_541_1_670 p))

private theorem ec59007_541_1_764 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_268 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec59007_541_1_71 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_408 ec59007_541_1_403) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_648 p (ec59007_541_1_268 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec59007_541_1_71 p)) ec59007_541_1_408 ec59007_541_1_403 (ec59007_541_1_644 p ec59007_541_1_227 (ec59007_541_1_268 p) (ec59007_541_1_612 p) (ec59007_541_1_694 p)) (ec59007_541_1_650 p (ec59007_541_1_71 p) ec59007_541_1_401 (nat_lit 6) (ec59007_541_1_698 p))

private theorem ec59007_541_1_765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_408 ec59007_541_1_403) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_764 p (ec59007_541_1_215 p).2.1

private theorem ec59007_541_1_766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec59007_541_1_71 p))) (Nat.mul (nat_lit 10000) ec59007_541_1_383) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_677 p (ec59007_541_1_71 p) ec59007_541_1_383 (nat_lit 10000) (ec59007_541_1_758 p)

private theorem ec59007_541_1_767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_271 p) (ec59007_541_1_268 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_385 ec59007_541_1_405) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_648 p (ec59007_541_1_271 p) (ec59007_541_1_268 p) ec59007_541_1_385 ec59007_541_1_405 (ec59007_541_1_644 p ec59007_541_1_180 (ec59007_541_1_271 p) (ec59007_541_1_595 p) (ec59007_541_1_697 p)) (ec59007_541_1_647 p ec59007_541_1_227 (ec59007_541_1_268 p) (ec59007_541_1_612 p) (ec59007_541_1_694 p))

private theorem ec59007_541_1_768 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_78 (ec59007_541_1_504 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_78 (ec59007_541_1_270 p) (ec59007_541_1_504 p) (ec59007_541_1_757 p)

private theorem ec59007_541_1_769 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (ec59007_541_1_270 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307 ec59007_541_1_78) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_666 p ec59007_541_1_78 (ec59007_541_1_270 p) (ec59007_541_1_504 p) (ec59007_541_1_757 p)

private theorem ec59007_541_1_770 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_541_1_270 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_307 ec59007_541_1_78) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_668 p ec59007_541_1_78 (ec59007_541_1_270 p) (ec59007_541_1_504 p) (ec59007_541_1_757 p)

private theorem ec59007_541_1_771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_385 ec59007_541_1_405) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_767 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_541_1_249 p) (ec59007_541_1_252 p) (ec59007_541_1_101 p))

private theorem ec59007_541_1_772 :
    @LT.lt Real Real.instLT ec59007_541_1_95 ec59007_541_1_373 :=
  ec59007_541_1_132 ec59007_541_1_487 (Nat.add ec59007_541_1_280 ec59007_541_1_295) ec59007_541_1_95 ec59007_541_1_373 ec59007_541_1_150 (Nat.mul (nat_lit 256) ec59007_541_1_182) (ec59007_541_1_501 ec59007_541_1_52 ec59007_541_1_111 (nat_lit 5865) (ec59007_541_1_495 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec59007_541_1_623)) (ec59007_541_1_500 ec59007_541_1_361 ec59007_541_1_182 (nat_lit 256) (ec59007_541_1_496 ec59007_541_1_50 ec59007_541_1_361 ec59007_541_1_243 ec59007_541_1_497)) (nat_lit 0) ((by decide +kernel)) ec59007_541_1_756

private theorem ec59007_541_1_773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 2457599)) ec59007_541_1_536) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_536 Bool.false (nat_lit 2457599) (ec59007_541_1_765 p)

private theorem ec59007_541_1_774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 2457599)) ec59007_541_1_527) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_527 Bool.false (nat_lit 2457599) (ec59007_541_1_771 p)

private theorem ec59007_541_1_775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (ec59007_541_1_270 p) ec59007_541_1_365 → @Eq Real (ec59007_541_1_270 p) (ec59007_541_1_104 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_387 ec59007_541_1_365) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_671 p (ec59007_541_1_104 p) (ec59007_541_1_270 p) ec59007_541_1_387 ec59007_541_1_365 (ec59007_541_1_766 p)

private theorem ec59007_541_1_776 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_541_1_270 p))) (Nat.mul (nat_lit 65536) ec59007_541_1_367) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_677 p (ec59007_541_1_270 p) ec59007_541_1_367 (nat_lit 65536) (ec59007_541_1_770 p)

private theorem ec59007_541_1_777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_31 ec59007_541_1_353 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_31 (ec59007_541_1_327 p) ec59007_541_1_353 (ec59007_541_1_768 p)

private theorem ec59007_541_1_778 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_541_1_327 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_307 ec59007_541_1_31) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_668 p ec59007_541_1_31 (ec59007_541_1_327 p) ec59007_541_1_353 (ec59007_541_1_768 p)

private theorem ec59007_541_1_779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (ec59007_541_1_327 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307 ec59007_541_1_31) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_666 p ec59007_541_1_31 (ec59007_541_1_327 p) ec59007_541_1_353 (ec59007_541_1_768 p)

private theorem ec59007_541_1_780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_507 p) (Nat.add ec59007_541_1_142 ec59007_541_1_204) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_541_1_507 p) ec59007_541_1_95 ec59007_541_1_373 ec59007_541_1_142 ec59007_541_1_204 (ec59007_541_1_509 p ec59007_541_1_52 ec59007_541_1_118 (nat_lit 5865) (ec59007_541_1_505 p (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_541_1_625 p))) (ec59007_541_1_510 p ec59007_541_1_361 ec59007_541_1_195 (nat_lit 256) (ec59007_541_1_503 p ec59007_541_1_50 ec59007_541_1_361 (ec59007_541_1_257 p) (ec59007_541_1_508 p))) ec59007_541_1_772

private theorem ec59007_541_1_781 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_507 p) ec59007_541_1_292 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_507 p) (Nat.add ec59007_541_1_290 ec59007_541_1_292) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_541_1_507 p) ec59007_541_1_290 ec59007_541_1_292 Bool.true Bool.false (ec59007_541_1_780 p)

private theorem ec59007_541_1_782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_513 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_534 ec59007_541_1_513) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_534 ec59007_541_1_513 Bool.false Bool.false (ec59007_541_1_774 p)

private theorem ec59007_541_1_783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) ec59007_541_1_245 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307 ec59007_541_1_5) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_666 p ec59007_541_1_5 ec59007_541_1_245 ec59007_541_1_168 (ec59007_541_1_777 p)

private theorem ec59007_541_1_784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_541_1_245) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_307 ec59007_541_1_5) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_668 p ec59007_541_1_5 ec59007_541_1_245 ec59007_541_1_168 (ec59007_541_1_777 p)

private theorem ec59007_541_1_785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_5 ec59007_541_1_168 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_5 ec59007_541_1_245 ec59007_541_1_168 (ec59007_541_1_777 p)

private theorem ec59007_541_1_786 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec59007_541_1_327 p)) (Nat.mul (nat_lit 100) ec59007_541_1_351) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_674 p (ec59007_541_1_327 p) ec59007_541_1_351 (nat_lit 100) (ec59007_541_1_779 p)

private theorem ec59007_541_1_787 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec59007_541_1_327 p))) (Nat.mul (nat_lit 256) ec59007_541_1_355) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_677 p (ec59007_541_1_327 p) ec59007_541_1_355 (nat_lit 256) (ec59007_541_1_778 p)

private theorem ec59007_541_1_788 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_248 p) ec59007_541_1_97) (Nat.add ec59007_541_1_426 ec59007_541_1_320) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_656 p (ec59007_541_1_248 p) ec59007_541_1_97 ec59007_541_1_426 ec59007_541_1_320 (ec59007_541_1_689 p) (ec59007_541_1_733 p)

private theorem ec59007_541_1_789 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_541_1_82 (ec59007_541_1_248 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_330 ec59007_541_1_426) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_744 p (ec59007_541_1_689 p)

private theorem ec59007_541_1_790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_250 p) ec59007_541_1_97) ec59007_541_1_533 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_541_1_270 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_250 p) ec59007_541_1_97) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_376 ec59007_541_1_533) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_675 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_541_1_270 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_250 p) ec59007_541_1_97) ec59007_541_1_376 ec59007_541_1_533 (ec59007_541_1_776 p)

private theorem ec59007_541_1_791 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_270 p) (ec59007_541_1_104 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_404 ec59007_541_1_384) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_651 p (ec59007_541_1_104 p) (ec59007_541_1_270 p) ec59007_541_1_404 ec59007_541_1_384 (ec59007_541_1_649 p (ec59007_541_1_71 p) ec59007_541_1_400 (nat_lit 10000) (ec59007_541_1_644 p ec59007_541_1_201 (ec59007_541_1_71 p) (ec59007_541_1_604 p) (ec59007_541_1_695 p))) (ec59007_541_1_647 p ec59007_541_1_141 (ec59007_541_1_270 p) (ec59007_541_1_580 p) (ec59007_541_1_700 p))

private theorem ec59007_541_1_792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_404 ec59007_541_1_384) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_791 p (ec59007_541_1_217 p)

private theorem ec59007_541_1_793 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_541_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_307 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_668 p (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 47148106964970537821208832288000)) (ec59007_541_1_785 p)

private theorem ec59007_541_1_794 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) ec59007_541_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_666 p (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 47148106964970537821208832288000)) (ec59007_541_1_785 p)

private theorem ec59007_541_1_795 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_541_1_245)) (Nat.mul (nat_lit 100) ec59007_541_1_342) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_677 p ec59007_541_1_245 ec59007_541_1_342 (nat_lit 100) (ec59007_541_1_784 p)

private theorem ec59007_541_1_796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_273 p) (ec59007_541_1_248 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_423 ec59007_541_1_417) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_671 p (ec59007_541_1_248 p) (ec59007_541_1_273 p) ec59007_541_1_423 ec59007_541_1_417 (ec59007_541_1_668 p ec59007_541_1_244 (ec59007_541_1_248 p) (ec59007_541_1_639 p) (ec59007_541_1_696 p)) (ec59007_541_1_666 p ec59007_541_1_238 (ec59007_541_1_273 p) (ec59007_541_1_633 p) (ec59007_541_1_699 p))

private theorem ec59007_541_1_797 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_423 ec59007_541_1_417) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_796 p (ec59007_541_1_264 p)

private theorem ec59007_541_1_798 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 2457599)) ec59007_541_1_523) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_523 Bool.false (nat_lit 2457599) (ec59007_541_1_792 p)

private theorem ec59007_541_1_799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_541_1_29 p) (ec59007_541_1_92 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_472 ec59007_541_1_386) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_675 p (ec59007_541_1_29 p) (ec59007_541_1_92 p) ec59007_541_1_472 ec59007_541_1_386 (ec59007_541_1_668 p ec59007_541_1_283 (ec59007_541_1_29 p) (ec59007_541_1_661 p) (ec59007_541_1_686 p)) (ec59007_541_1_748 p)

private theorem ec59007_541_1_800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec59007_541_1_52) (Nat.mul (nat_lit 1048576) ec59007_541_1_321) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_680 p (nat_lit 1048576) (ec59007_541_1_794 p)

private theorem ec59007_541_1_801 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec59007_541_1_52)) (Nat.mul (nat_lit 18446744073709551616) ec59007_541_1_331) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_677 p ec59007_541_1_52 ec59007_541_1_331 (nat_lit 18446744073709551616) (ec59007_541_1_793 p)

private theorem ec59007_541_1_802 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec59007_541_1_52) (Nat.mul (nat_lit 70) ec59007_541_1_321) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_680 p (nat_lit 70) (ec59007_541_1_794 p)

private theorem ec59007_541_1_803 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) ec59007_541_1_98 ec59007_541_1_337 → @LT.lt Real Real.instLT ec59007_541_1_254 ec59007_541_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_357 ec59007_541_1_337) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_675 p ec59007_541_1_254 ec59007_541_1_98 ec59007_541_1_357 ec59007_541_1_337 (ec59007_541_1_795 p)

private theorem ec59007_541_1_804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_336 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_251 p) (ec59007_541_1_93 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_338 ec59007_541_1_564) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_719 p (ec59007_541_1_656 p (ec59007_541_1_251 p) (ec59007_541_1_93 p) ec59007_541_1_418 ec59007_541_1_454 (ec59007_541_1_647 p ec59007_541_1_246 (ec59007_541_1_251 p) (ec59007_541_1_626 p) (ec59007_541_1_688 p)) (ec59007_541_1_647 p ec59007_541_1_287 (ec59007_541_1_93 p) (ec59007_541_1_636 p) (ec59007_541_1_643 p)))

private theorem ec59007_541_1_805 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_552 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_529 ec59007_541_1_552) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_529 ec59007_541_1_552 Bool.false Bool.false (ec59007_541_1_798 p)

private theorem ec59007_541_1_806 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 638975999999)) ec59007_541_1_560) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_560 Bool.false (nat_lit 638975999999) (ec59007_541_1_797 p)

private theorem ec59007_541_1_807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_541_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add (nat_lit 0) ec59007_541_1_321) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_675 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_541_1_52 (nat_lit 0) ec59007_541_1_321 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_541_1_669 p)) (ec59007_541_1_794 p)

private theorem ec59007_541_1_808 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add (nat_lit 0) ec59007_541_1_321) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_807 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec59007_541_1_809 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_507 p) (Nat.add ec59007_541_1_290 ec59007_541_1_292) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_781 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_541_1_507 p) ec59007_541_1_277 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_541_1_507 p) ec59007_541_1_361 (ec59007_541_1_65 p) ec59007_541_1_182 ec59007_541_1_155 (ec59007_541_1_505 p ec59007_541_1_50 ec59007_541_1_361 (ec59007_541_1_257 p) (ec59007_541_1_508 p)) (ec59007_541_1_503 p ec59007_541_1_12 (ec59007_541_1_65 p) ec59007_541_1_143 (ec59007_541_1_610 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec59007_541_1_348 (ec59007_541_1_46 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec59007_541_1_684)))

private theorem ec59007_541_1_810 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (ec59007_541_1_248 p) ec59007_541_1_425 → @LT.lt Real Real.instLT ec59007_541_1_82 (ec59007_541_1_248 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_346 ec59007_541_1_425) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_675 p ec59007_541_1_82 (ec59007_541_1_248 p) ec59007_541_1_346 ec59007_541_1_425 (ec59007_541_1_801 p)

private theorem ec59007_541_1_811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_541_1_25 ec59007_541_1_245 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_477 ec59007_541_1_334) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_676 p ec59007_541_1_25 ec59007_541_1_245 ec59007_541_1_477 ec59007_541_1_334 (ec59007_541_1_668 p ec59007_541_1_296 ec59007_541_1_25 (ec59007_541_1_663 p) (ec59007_541_1_670 p)) (ec59007_541_1_783 p)

private theorem ec59007_541_1_812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_477 ec59007_541_1_334) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_811 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec59007_541_1_813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 11787026741242634453384193637279)) ec59007_541_1_335) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_335 Bool.true (nat_lit 11787026741242634453384193637279) (ec59007_541_1_808 p)

private theorem ec59007_541_1_814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_541_1_95 (ec59007_541_1_110 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_132 (ec59007_541_1_488 p) (Nat.add ec59007_541_1_290 ec59007_541_1_292) ec59007_541_1_95 (ec59007_541_1_110 p) ec59007_541_1_150 (Nat.mul (nat_lit 256) ec59007_541_1_154) (ec59007_541_1_510 p ec59007_541_1_52 ec59007_541_1_111 (nat_lit 5865) (ec59007_541_1_503 p (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_541_1_625 p))) (ec59007_541_1_509 p (ec59007_541_1_65 p) ec59007_541_1_154 (nat_lit 256) (ec59007_541_1_505 p ec59007_541_1_12 (ec59007_541_1_65 p) ec59007_541_1_143 (ec59007_541_1_610 p))) (nat_lit 0) ((by decide +kernel)) (ec59007_541_1_809 p)

private theorem ec59007_541_1_815 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_338 ec59007_541_1_564) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_804 p ((ec59007_541_1_291 p).2.2.2.2.2.2.2.2.2.2.1 ((ec59007_541_1_291 p).1 ((ec59007_541_1_200 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_541_1_46 p) (ec59007_541_1_4 p) (ec59007_541_1_685 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_541_1_4 p) (ec59007_541_1_46 p) (ec59007_541_1_54 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_541_1_249 p) (ec59007_541_1_64 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_541_1_252 p) (ec59007_541_1_249 p) ((ec59007_541_1_215 p).1 (ec59007_541_1_446 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_541_1_249 p) (ec59007_541_1_252 p) (ec59007_541_1_101 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_541_1_64 p) (ec59007_541_1_249 p) (ec59007_541_1_300 p)))))

private theorem ec59007_541_1_816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_269 p) (ec59007_541_1_129 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_378 ec59007_541_1_352) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_651 p (ec59007_541_1_129 p) (ec59007_541_1_269 p) ec59007_541_1_378 ec59007_541_1_352 (ec59007_541_1_649 p (ec59007_541_1_65 p) ec59007_541_1_366 (nat_lit 300) (ec59007_541_1_644 p ec59007_541_1_117 (ec59007_541_1_65 p) (ec59007_541_1_570 p) (ec59007_541_1_701 p))) (ec59007_541_1_647 p ec59007_541_1_79 (ec59007_541_1_269 p) (ec59007_541_1_512 p) (ec59007_541_1_703 p))

private theorem ec59007_541_1_817 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 1599)) ec59007_541_1_548) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_548 Bool.false (nat_lit 1599) (ec59007_541_1_812 p)

private theorem ec59007_541_1_818 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_378 ec59007_541_1_352) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_816 p (ec59007_541_1_218 p)

private theorem ec59007_541_1_819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_563 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_360 ec59007_541_1_563) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_360 ec59007_541_1_563 Bool.true Bool.false (ec59007_541_1_813 p)

private theorem ec59007_541_1_820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_482 p) (Nat.add ec59007_541_1_149 ec59007_541_1_209) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_541_1_482 p) ec59007_541_1_95 (ec59007_541_1_110 p) ec59007_541_1_149 ec59007_541_1_209 (ec59007_541_1_486 p ec59007_541_1_52 ec59007_541_1_114 (nat_lit 5865) (ec59007_541_1_479 p (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec59007_541_1_622 p))) (ec59007_541_1_484 p (ec59007_541_1_65 p) ec59007_541_1_179 (nat_lit 256) (ec59007_541_1_483 p ec59007_541_1_38 (ec59007_541_1_65 p) (ec59007_541_1_371 p) (ec59007_541_1_480 p))) (ec59007_541_1_814 p)

private theorem ec59007_541_1_821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_482 p) (Nat.mul (Nat.succ (nat_lit 299)) ec59007_541_1_288) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_485 p ec59007_541_1_288 Bool.true (nat_lit 299) (ec59007_541_1_820 p)

private theorem ec59007_541_1_822 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 2457599)) ec59007_541_1_585) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_585 Bool.false (nat_lit 2457599) (ec59007_541_1_815 p)

private theorem ec59007_541_1_823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec59007_541_1_511) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_511 Bool.false (nat_lit 1638399) (ec59007_541_1_818 p)

private theorem ec59007_541_1_824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_482 p) ec59007_541_1_303 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_482 p) (Nat.add ec59007_541_1_306 ec59007_541_1_303) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_541_1_482 p) ec59007_541_1_306 ec59007_541_1_303 Bool.true Bool.false (ec59007_541_1_821 p)

private theorem ec59007_541_1_825 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_482 p) (Nat.add ec59007_541_1_306 ec59007_541_1_303) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_824 p (ec59007_541_1_485 p ec59007_541_1_289 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_541_1_482 p) (ec59007_541_1_129 p) (ec59007_541_1_269 p) ec59007_541_1_208 ec59007_541_1_146 (ec59007_541_1_486 p (ec59007_541_1_65 p) ec59007_541_1_183 (nat_lit 300) (ec59007_541_1_479 p ec59007_541_1_38 (ec59007_541_1_65 p) (ec59007_541_1_371 p) (ec59007_541_1_480 p))) (ec59007_541_1_483 p ec59007_541_1_8 (ec59007_541_1_269 p) ec59007_541_1_164 (ec59007_541_1_598 p)) (ec59007_541_1_218 p)))

private theorem ec59007_541_1_826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_559 ec59007_541_1_561) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_720 p (ec59007_541_1_653 p ec59007_541_1_558 Bool.false (nat_lit 24561254399) (ec59007_541_1_651 p (ec59007_541_1_248 p) (ec59007_541_1_273 p) ec59007_541_1_427 ec59007_541_1_411 (ec59007_541_1_644 p ec59007_541_1_261 (ec59007_541_1_248 p) (ec59007_541_1_628 p) (ec59007_541_1_687 p)) (ec59007_541_1_647 p ec59007_541_1_233 (ec59007_541_1_273 p) (ec59007_541_1_619 p) (ec59007_541_1_691 p)) (ec59007_541_1_264 p)))

private theorem ec59007_541_1_827 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_478 p) (ec59007_541_1_473 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_406 ec59007_541_1_414) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_728 p (ec59007_541_1_666 p ec59007_541_1_226 (ec59007_541_1_473 p) (ec59007_541_1_627 p) (ec59007_541_1_702 p))

private theorem ec59007_541_1_828 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_406 ec59007_541_1_414) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_827 p (ec59007_541_1_474 p).2

private theorem ec59007_541_1_829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_646 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_336 p) ec59007_541_1_256) (Nat.add ec59007_541_1_345 ec59007_541_1_339) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_717 p (ec59007_541_1_723 p)

private theorem ec59007_541_1_830 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_541_1_91 (ec59007_541_1_282 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec59007_541_1_81 (ec59007_541_1_429 p) (Nat.add ec59007_541_1_306 ec59007_541_1_303) ec59007_541_1_91 (ec59007_541_1_282 p) (Nat.mul (nat_lit 439875) ec59007_541_1_127) (Nat.mul (nat_lit 64) ec59007_541_1_161) (ec59007_541_1_484 p ec59007_541_1_52 ec59007_541_1_127 (nat_lit 439875) (ec59007_541_1_483 p (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec59007_541_1_622 p))) (ec59007_541_1_486 p (ec59007_541_1_269 p) ec59007_541_1_161 (nat_lit 64) (ec59007_541_1_479 p ec59007_541_1_8 (ec59007_541_1_269 p) ec59007_541_1_164 (ec59007_541_1_598 p))) (nat_lit 3) ((by decide +kernel)) (ec59007_541_1_825 p)

private theorem ec59007_541_1_831 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_597 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_607 ec59007_541_1_597) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_607 ec59007_541_1_597 Bool.false Bool.false (ec59007_541_1_826 p)

private theorem ec59007_541_1_832 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 1599)) ec59007_541_1_549) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_549 Bool.false (nat_lit 1599) (ec59007_541_1_828 p)

private theorem ec59007_541_1_833 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_541_1_273 p) (ec59007_541_1_71 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_419 ec59007_541_1_377) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_679 p (ec59007_541_1_273 p) (ec59007_541_1_71 p) ec59007_541_1_419 ec59007_541_1_377 (ec59007_541_1_668 p ec59007_541_1_238 (ec59007_541_1_273 p) (ec59007_541_1_633 p) (ec59007_541_1_699 p)) (ec59007_541_1_759 p)

private theorem ec59007_541_1_834 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_419 ec59007_541_1_377) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_833 p (ec59007_541_1_445 p)

private theorem ec59007_541_1_835 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_569 ec59007_541_1_553) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_569 ec59007_541_1_553 Bool.false Bool.false (ec59007_541_1_653 p ec59007_541_1_567 Bool.false (nat_lit 2457599) (ec59007_541_1_648 p (ec59007_541_1_251 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec59007_541_1_44 p)) ec59007_541_1_416 ec59007_541_1_451 (ec59007_541_1_644 p ec59007_541_1_246 (ec59007_541_1_251 p) (ec59007_541_1_626 p) (ec59007_541_1_688 p)) (ec59007_541_1_650 p (ec59007_541_1_44 p) ec59007_541_1_434 (nat_lit 200) (ec59007_541_1_647 p ec59007_541_1_275 (ec59007_541_1_44 p) (ec59007_541_1_634 p) (ec59007_541_1_683 p))) (ec59007_541_1_200 p).2.1)) (ec59007_541_1_755 p)

private theorem ec59007_541_1_836 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_250 p) ec59007_541_1_97) (Nat.add ec59007_541_1_457 ec59007_541_1_343) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_678 p (ec59007_541_1_250 p) ec59007_541_1_97 ec59007_541_1_457 ec59007_541_1_343 (ec59007_541_1_693 p) (ec59007_541_1_800 p)

private theorem ec59007_541_1_837 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (Nat.add (Nat.add ec59007_541_1_662 ec59007_541_1_682) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec59007_541_1_355) ec59007_541_1_457)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (Nat.add ec59007_541_1_662 ec59007_541_1_682) s → @LE.le Real Real.instLE (ec59007_541_1_250 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec59007_541_1_327 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) (Nat.add ec59007_541_1_662 ec59007_541_1_682) (ec59007_541_1_250 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec59007_541_1_327 p)) ec59007_541_1_457 (Nat.mul (nat_lit 256) ec59007_541_1_355) (ec59007_541_1_693 p) (ec59007_541_1_787 p)

private theorem ec59007_541_1_838 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (Nat.add (Nat.add ec59007_541_1_662 ec59007_541_1_682) (Nat.mul (Nat.succ (nat_lit 624)) (Nat.add (Nat.mul (nat_lit 256) ec59007_541_1_355) ec59007_541_1_457)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (Nat.add ec59007_541_1_662 ec59007_541_1_682) s → @LE.le Real Real.instLE (ec59007_541_1_250 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec59007_541_1_327 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_837 p (nat_lit 624)

private theorem ec59007_541_1_839 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (Nat.add ec59007_541_1_662 ec59007_541_1_682) s → @LE.le Real Real.instLE (ec59007_541_1_250 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec59007_541_1_327 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_838 p ((by decide +kernel))

private theorem ec59007_541_1_840 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (Nat.add ec59007_541_1_662 ec59007_541_1_682) Bool.true → @LE.le Real Real.instLE (ec59007_541_1_250 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec59007_541_1_327 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_839 p Bool.true

private theorem ec59007_541_1_841 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_554 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_555 ec59007_541_1_554) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_555 ec59007_541_1_554 Bool.false Bool.false (ec59007_541_1_832 p)

private theorem ec59007_541_1_842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) (Nat.add ec59007_541_1_174 ec59007_541_1_230) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_547 p ec59007_541_1_91 (ec59007_541_1_282 p) ec59007_541_1_174 ec59007_541_1_230 (ec59007_541_1_544 p ec59007_541_1_52 ec59007_541_1_144 (nat_lit 439875) (ec59007_541_1_541 p (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec59007_541_1_657 p))) (ec59007_541_1_546 p (ec59007_541_1_269 p) ec59007_541_1_219 (nat_lit 64) (ec59007_541_1_539 p ec59007_541_1_75 (ec59007_541_1_269 p) ec59007_541_1_421 (ec59007_541_1_542 p))) (ec59007_541_1_830 p)

private theorem ec59007_541_1_843 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) (Nat.mul (Nat.succ (nat_lit 9)) ec59007_541_1_329) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_545 p ec59007_541_1_329 Bool.true (nat_lit 9) (ec59007_541_1_842 p)

private theorem ec59007_541_1_844 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_541_1_254 ec59007_541_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_341 ec59007_541_1_328) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_737 p (ec59007_541_1_732 p)

private theorem ec59007_541_1_845 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_341 ec59007_541_1_328) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_844 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

private theorem ec59007_541_1_846 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 638975999999)) ec59007_541_1_532) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_532 Bool.false (nat_lit 638975999999) (ec59007_541_1_834 p)

private theorem ec59007_541_1_847 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) ec59007_541_1_216 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) (Nat.add ec59007_541_1_350 ec59007_541_1_216) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_550 p ec59007_541_1_350 ec59007_541_1_216 Bool.true Bool.true (ec59007_541_1_843 p)

private theorem ec59007_541_1_848 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 196607)) ec59007_541_1_489) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_489 Bool.true (nat_lit 196607) (ec59007_541_1_845 p)

private theorem ec59007_541_1_849 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) (Nat.add ec59007_541_1_350 ec59007_541_1_216) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_847 p (ec59007_541_1_545 p ec59007_541_1_175 Bool.true (nat_lit 4370077) (ec59007_541_1_547 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_541_1_52 (nat_lit 0) ec59007_541_1_170 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_541_1_538 p)) (ec59007_541_1_664 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec59007_541_1_850 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_583 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_491 ec59007_541_1_583) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_491 ec59007_541_1_583 Bool.true Bool.true (ec59007_541_1_848 p)

private theorem ec59007_541_1_851 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_541_1_92 p) (ec59007_541_1_521 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_389 ec59007_541_1_399) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_760 p (ec59007_541_1_730 p)

private theorem ec59007_541_1_852 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_541_1_82 (ec59007_541_1_248 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_346 ec59007_541_1_425) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_810 p (ec59007_541_1_666 p ec59007_541_1_244 (ec59007_541_1_248 p) (ec59007_541_1_639 p) (ec59007_541_1_696 p))

private theorem ec59007_541_1_853 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_347 ec59007_541_1_551) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_761 p (ec59007_541_1_750 p)

private theorem ec59007_541_1_854 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_473 p) (ec59007_541_1_340 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_415 ec59007_541_1_363) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_710 p (ec59007_541_1_786 p)

private theorem ec59007_541_1_855 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_521 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_396 ec59007_541_1_566) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_753 p (ec59007_541_1_763 p)

private theorem ec59007_541_1_856 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_541_1_269 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_248 p) ec59007_541_1_97) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_368 ec59007_541_1_518) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_718 p (ec59007_541_1_788 p)

private theorem ec59007_541_1_857 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_368 ec59007_541_1_518) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_856 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_541_1_248 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec59007_541_1_46 p) ec59007_541_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)

private theorem ec59007_541_1_858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_396 ec59007_541_1_566) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_855 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec59007_541_1_516 p) (ec59007_541_1_475 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec59007_541_1_235 (ec59007_541_1_475 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))) ((by decide +kernel))).1 (ec59007_541_1_474 p).1)

private theorem ec59007_541_1_859 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 24)) ec59007_541_1_578) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_578 Bool.true (nat_lit 24) (ec59007_541_1_857 p)

private theorem ec59007_541_1_860 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 1599)) ec59007_541_1_590) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_590 Bool.false (nat_lit 1599) (ec59007_541_1_858 p)

private theorem ec59007_541_1_861 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_415 ec59007_541_1_363) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_854 p (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec59007_541_1_241 p) (ec59007_541_1_314 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec59007_541_1_64 p)) (ec59007_541_1_473 p) (ec59007_541_1_340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_q842 (ec59007_541_1_286 p (ec59007_541_1_314 p)) (ec59007_541_1_473 p) (ec59007_541_1_492 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec59007_541_1_241 p) (ec59007_541_1_314 p) (ec59007_541_1_323 p) (ec59007_541_1_402 p) (ec59007_541_1_492 p) (ec59007_541_1_247 p) (ec59007_541_1_322 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec59007_541_1_314 p) (ec59007_541_1_323 p) ec59007_541_1_52 (ec59007_541_1_323 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_q842 (ec59007_541_1_323 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec59007_541_1_314 p) (ec59007_541_1_241 p) (ec59007_541_1_402 p) (ec59007_541_1_323 p) (ec59007_541_1_492 p) (ec59007_541_1_322 p) (ec59007_541_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec59007_541_1_314 p) ec59007_541_1_52 (ec59007_541_1_323 p) (ec59007_541_1_323 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec59007_541_1_323 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale_q842 (ec59007_541_1_241 p) (nat_lit 100) (ec59007_541_1_64 p) (ec59007_541_1_327 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_541_1_327 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec59007_541_1_314 p) (ec59007_541_1_64 p) Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec59007_541_1_236 (ec59007_541_1_64 p) Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 100)))))

private theorem ec59007_541_1_862 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_587 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_581 ec59007_541_1_587) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_581 ec59007_541_1_587 Bool.true Bool.false (ec59007_541_1_859 p)

private theorem ec59007_541_1_863 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 1599)) ec59007_541_1_524) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_524 Bool.false (nat_lit 1599) (ec59007_541_1_861 p)

private theorem ec59007_541_1_864 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_531 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_591 ec59007_541_1_531) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_591 ec59007_541_1_531 Bool.false Bool.false (ec59007_541_1_860 p)

private theorem ec59007_541_1_865 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_538 p) (Nat.add ec59007_541_1_428 ec59007_541_1_424) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_550 p ec59007_541_1_428 ec59007_541_1_424 Bool.true Bool.true (ec59007_541_1_550 p ec59007_541_1_228 ec59007_541_1_333 Bool.false Bool.true (ec59007_541_1_545 p ec59007_541_1_212 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_541_1_538 p) ec59007_541_1_83 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_541_1_185 (nat_lit 0) (ec59007_541_1_541 p ec59007_541_1_23 ec59007_541_1_83 ec59007_541_1_152 (ec59007_541_1_635 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_541_1_538 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec59007_541_1_83 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)))) (ec59007_541_1_545 p ec59007_541_1_310 Bool.true (nat_lit 4095) (ec59007_541_1_547 p ec59007_541_1_259 ec59007_541_1_87 ec59007_541_1_222 ec59007_541_1_190 (ec59007_541_1_544 p ec59007_541_1_245 ec59007_541_1_207 (nat_lit 10) (ec59007_541_1_541 p ec59007_541_1_35 ec59007_541_1_245 ec59007_541_1_267 (ec59007_541_1_620 p))) (ec59007_541_1_546 p ec59007_541_1_52 ec59007_541_1_170 (nat_lit 7) (ec59007_541_1_664 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec59007_541_1_45 ec59007_541_1_354 (Nat.add ec59007_541_1_167 ec59007_541_1_115) ec59007_541_1_259 ec59007_541_1_87 (Nat.mul (nat_lit 10) ec59007_541_1_133) (Nat.mul (nat_lit 7) ec59007_541_1_77) (ec59007_541_1_397 ec59007_541_1_245 ec59007_541_1_133 (nat_lit 10) (ec59007_541_1_393 ec59007_541_1_22 ec59007_541_1_245 ec59007_541_1_148 ec59007_541_1_392)) (ec59007_541_1_398 ec59007_541_1_52 ec59007_541_1_77 (nat_lit 7) (ec59007_541_1_390 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec59007_541_1_577)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_391 ec59007_541_1_254 ec59007_541_1_98 ec59007_541_1_167 ec59007_541_1_115 (ec59007_541_1_398 ec59007_541_1_245 ec59007_541_1_109 (nat_lit 100) (ec59007_541_1_390 ec59007_541_1_22 ec59007_541_1_245 ec59007_541_1_148 ec59007_541_1_392)) (ec59007_541_1_397 ec59007_541_1_52 ec59007_541_1_69 (nat_lit 70) (ec59007_541_1_393 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec59007_541_1_577)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2))))) (ec59007_541_1_849 p)

private theorem ec59007_541_1_866 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_270 p) (ec59007_541_1_104 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_387 ec59007_541_1_365) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_775 p (ec59007_541_1_769 p)

private theorem ec59007_541_1_867 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_387 ec59007_541_1_365) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_866 p (ec59007_541_1_217 p)

private theorem ec59007_541_1_868 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_540 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_530 ec59007_541_1_540) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_530 ec59007_541_1_540 Bool.false Bool.false (ec59007_541_1_863 p)

private theorem ec59007_541_1_869 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 63897599)) ec59007_541_1_514) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_514 Bool.false (nat_lit 63897599) (ec59007_541_1_867 p)

private theorem ec59007_541_1_870 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_541_1_316 (ec59007_541_1_269 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec59007_541_1_112 (ec59007_541_1_515 p) (Nat.add ec59007_541_1_428 ec59007_541_1_424) ec59007_541_1_316 (ec59007_541_1_269 p) (Nat.add ec59007_541_1_178 ec59007_541_1_225) (ec59007_541_1_136 ec59007_541_1_75) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_541_1_538 p) ec59007_541_1_83 ec59007_541_1_260 ec59007_541_1_178 ec59007_541_1_225 (ec59007_541_1_539 p ec59007_541_1_23 ec59007_541_1_83 ec59007_541_1_152 (ec59007_541_1_635 p)) (ec59007_541_1_546 p ec59007_541_1_245 ec59007_541_1_203 (nat_lit 64) (ec59007_541_1_539 p ec59007_541_1_35 ec59007_541_1_245 ec59007_541_1_267 (ec59007_541_1_620 p)))) (ec59007_541_1_541 p ec59007_541_1_75 (ec59007_541_1_269 p) ec59007_541_1_421 (ec59007_541_1_542 p)) (nat_lit 639) ((by decide +kernel)) (ec59007_541_1_865 p)

private theorem ec59007_541_1_871 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_541_1_270 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_336 p) ec59007_541_1_256) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_380 ec59007_541_1_490) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_654 p (ec59007_541_1_270 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_336 p) ec59007_541_1_256) ec59007_541_1_380 ec59007_541_1_490 (ec59007_541_1_644 p ec59007_541_1_141 (ec59007_541_1_270 p) (ec59007_541_1_580 p) (ec59007_541_1_700 p)) (ec59007_541_1_829 p)

private theorem ec59007_541_1_872 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_529 ec59007_541_1_552) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_805 p (ec59007_541_1_773 p)

private theorem ec59007_541_1_873 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_541_1_248 p) ec59007_541_1_82 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_541_1_248 p) ec59007_541_1_82) (ec59007_541_1_269 p) ec59007_541_1_316 (ec59007_541_1_41 (nat_lit 64) (ec59007_541_1_248 p) ec59007_541_1_52 ((ec59007_541_1_214 p).1 (ec59007_541_1_685 p))) (ec59007_541_1_870 p)

private theorem ec59007_541_1_874 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_541_1_82 (ec59007_541_1_248 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_541_1_248 p) ec59007_541_1_82 (ec59007_541_1_873 p)

private theorem ec59007_541_1_875 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_608 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_600 ec59007_541_1_608) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_600 ec59007_541_1_608 Bool.false Bool.false (ec59007_541_1_872 p)

private theorem ec59007_541_1_876 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_541_1_254 ec59007_541_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_357 ec59007_541_1_337) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_803 p (ec59007_541_1_802 p)

private theorem ec59007_541_1_877 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_357 ec59007_541_1_337) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_876 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

private theorem ec59007_541_1_878 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 15)) ec59007_541_1_494) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_494 Bool.true (nat_lit 15) (ec59007_541_1_877 p)

private theorem ec59007_541_1_879 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_534 ec59007_541_1_513) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_782 p (ec59007_541_1_823 p)

private theorem ec59007_541_1_880 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_586 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_502 ec59007_541_1_586) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_502 ec59007_541_1_586 Bool.true Bool.true (ec59007_541_1_878 p)

private theorem ec59007_541_1_881 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_360 ec59007_541_1_563) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_819 p (ec59007_541_1_806 p)

private theorem ec59007_541_1_882 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_541_1_270 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_250 p) ec59007_541_1_97) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_376 ec59007_541_1_533) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_790 p (ec59007_541_1_836 p)

private theorem ec59007_541_1_883 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_376 ec59007_541_1_533) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_882 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_541_1_250 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec59007_541_1_47 p) ec59007_541_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1)

private theorem ec59007_541_1_884 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 974)) ec59007_541_1_582) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_582 Bool.true (nat_lit 974) (ec59007_541_1_883 p)

private theorem ec59007_541_1_885 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_555 ec59007_541_1_554) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_841 p (ec59007_541_1_817 p)

private theorem ec59007_541_1_886 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_574 ec59007_541_1_517) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_762 p (ec59007_541_1_869 p)

private theorem ec59007_541_1_887 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_602 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_603 ec59007_541_1_602) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_603 ec59007_541_1_602 Bool.false Bool.false (ec59007_541_1_886 p)

private theorem ec59007_541_1_888 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_581 ec59007_541_1_587) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_862 p (ec59007_541_1_822 p)

private theorem ec59007_541_1_889 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_330 ec59007_541_1_426) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_789 p (ec59007_541_1_874 p)

private theorem ec59007_541_1_890 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.mul (Nat.succ (nat_lit 24561254374)) ec59007_541_1_520) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_653 p ec59007_541_1_520 Bool.true (nat_lit 24561254374) (ec59007_541_1_889 p)

private theorem ec59007_541_1_891 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_605 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_621 ec59007_541_1_605) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_621 ec59007_541_1_605 Bool.true Bool.true (ec59007_541_1_888 p)

private theorem ec59007_541_1_892 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_575 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_526 ec59007_541_1_575) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_526 ec59007_541_1_575 Bool.true Bool.false (ec59007_541_1_890 p)

private theorem ec59007_541_1_893 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_491 ec59007_541_1_583) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_850 p (ec59007_541_1_853 p)

private theorem ec59007_541_1_894 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_576 ec59007_541_1_584) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_742 p (ec59007_541_1_884 p)

private theorem ec59007_541_1_895 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_630 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_606 ec59007_541_1_630) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_606 ec59007_541_1_630 Bool.true Bool.false (ec59007_541_1_893 p)

private theorem ec59007_541_1_896 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_530 ec59007_541_1_540) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_868 p (ec59007_541_1_846 p)

private theorem ec59007_541_1_897 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_618 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_599 ec59007_541_1_618) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_599 ec59007_541_1_618 Bool.false Bool.true (ec59007_541_1_896 p)

private theorem ec59007_541_1_898 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_600 ec59007_541_1_608) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_875 p (ec59007_541_1_835 p)

private theorem ec59007_541_1_899 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_641 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_631 ec59007_541_1_641) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_631 ec59007_541_1_641 Bool.false Bool.true (ec59007_541_1_898 p)

private theorem ec59007_541_1_900 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_607 ec59007_541_1_597) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_831 p (ec59007_541_1_879 p)

private theorem ec59007_541_1_901 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_346 ec59007_541_1_425) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_852 p (ec59007_541_1_874 p)

private theorem ec59007_541_1_902 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.mul (Nat.succ (nat_lit 638975999999)) ec59007_541_1_525) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_672 p ec59007_541_1_525 Bool.true (nat_lit 638975999999) (ec59007_541_1_901 p)

private theorem ec59007_541_1_903 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_502 ec59007_541_1_586) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_880 p (ec59007_541_1_881 p)

private theorem ec59007_541_1_904 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_632 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_611 ec59007_541_1_632) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_611 ec59007_541_1_632 Bool.true Bool.false (ec59007_541_1_903 p)

private theorem ec59007_541_1_905 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_603 ec59007_541_1_602) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_887 p (ec59007_541_1_885 p)

private theorem ec59007_541_1_906 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_599 ec59007_541_1_618) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_897 p (ec59007_541_1_894 p)

private theorem ec59007_541_1_907 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_638 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_637 ec59007_541_1_638) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_637 ec59007_541_1_638 Bool.true Bool.true (ec59007_541_1_906 p)

private theorem ec59007_541_1_908 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_606 ec59007_541_1_630) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_895 p (ec59007_541_1_900 p)

private theorem ec59007_541_1_909 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) ec59007_541_1_681 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_646 p) (Nat.add ec59007_541_1_660 ec59007_541_1_681) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_652 p ec59007_541_1_660 ec59007_541_1_681 Bool.true Bool.true (ec59007_541_1_908 p)

private theorem ec59007_541_1_910 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_611 ec59007_541_1_632) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_904 p (ec59007_541_1_905 p)

private theorem ec59007_541_1_911 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) ec59007_541_1_682 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_662 ec59007_541_1_682) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_673 p ec59007_541_1_662 ec59007_541_1_682 Bool.true Bool.true (ec59007_541_1_910 p)

private theorem ec59007_541_1_912 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_541_1_55 p) (OAI.NumberTheory.ABC.Effective.Params.X p)) → @LT.lt Real Real.instLT (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_541_1_55 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_541_1_55 p) (OAI.NumberTheory.ABC.Effective.Params.X p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec59007_541_1_55 p) (OAI.NumberTheory.ABC.Effective.Params.X p) h

private theorem ec59007_541_1_913 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_541_1_55 p) (OAI.NumberTheory.ABC.Effective.Params.X p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_541_1_55 p) (OAI.NumberTheory.ABC.Effective.Params.X p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 1812300694339616188729943654400) ec59007_541_1_297 (ec59007_541_1_640 p) (Nat.add ec59007_541_1_660 ec59007_541_1_681) (ec59007_541_1_909 p (ec59007_541_1_899 p (ec59007_541_1_891 p (ec59007_541_1_892 p (ec59007_541_1_653 p ec59007_541_1_571 Bool.false (nat_lit 2457599) (ec59007_541_1_871 p (ec59007_541_1_41 (nat_lit 8) (ec59007_541_1_250 p) (ec59007_541_1_327 p) ((ec59007_541_1_213 p).1 (ec59007_541_1_446 p)) (ec59007_541_1_840 p (ec59007_541_1_911 p (ec59007_541_1_907 p (ec59007_541_1_673 p ec59007_541_1_615 ec59007_541_1_601 Bool.false Bool.true (ec59007_541_1_864 p (ec59007_541_1_672 p ec59007_541_1_522 Bool.false (nat_lit 1599) (ec59007_541_1_851 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_541_1_55 p) (ec59007_541_1_516 p) (OAI.NumberTheory.ABC.Scale.mstar_le_q842 (OAI.NumberTheory.ABC.Effective.Params.σ p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_541_1_55 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_541_1_430 p)) (ec59007_541_1_912 p h)))))) (ec59007_541_1_673 p ec59007_541_1_562 ec59007_541_1_528 Bool.true Bool.true (ec59007_541_1_672 p ec59007_541_1_557 Bool.true (nat_lit 1599) (ec59007_541_1_799 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_541_1_55 p) (ec59007_541_1_912 p h) (ec59007_541_1_430 p)))) (ec59007_541_1_902 p))))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- The jump scale itself, not merely its logarithm, fits. -/
private lemma mstar : p.σ.mstar ≤ p.X := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec59007_541_1_55 p) (OAI.NumberTheory.ABC.Effective.Params.X p)) (ec59007_541_1_913 p))

open OAI.NumberTheory.Transcendence.Tensor

private theorem ec59007_1931_1_12 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec59007_1931_1_40 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_12 p).2

private theorem ec59007_1931_1_51 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_40 p).1

private theorem ec59007_1931_1_53 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_40 p).2

private theorem ec59007_1931_1_54 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)

private theorem ec59007_1931_1_57 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_53 p).2

private theorem ec59007_1931_1_86 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_57 p).2

private theorem ec59007_1931_1_92 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_86 p).1

private theorem ec59007_1931_1_117 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_68 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_68 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_68 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_68 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_68 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_68 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_68 p) → @LE.le Real Real.instLE (ec59007_1931_1_68 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_68 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_1931_1_68 p)

private theorem ec59007_1931_1_133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_73 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_73 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_73 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_73 p) → @LE.le Real Real.instLE (ec59007_1931_1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_1931_1_73 p)

private theorem ec59007_1931_1_137 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec59007_1931_1_99 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec59007_1931_1_99 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec59007_1931_1_99

private theorem ec59007_1931_1_268 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel))

private theorem ec59007_1931_1_273 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))

private theorem ec59007_1931_1_278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1931_1_62)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1931_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1931_1_62) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1931_1_62 ((by decide +kernel))).2

private theorem ec59007_1931_1_280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1931_1_63)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1931_1_63)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1931_1_63) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_54 p ec59007_1931_1_63 ((by decide +kernel))).2

private theorem ec59007_1931_1_314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1931_1_63)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_280 p).2.1

private theorem ec59007_1931_1_315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1931_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_278 p).2.1

private theorem ec59007_1931_1_316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1931_1_89)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_54 p ec59007_1931_1_89 ((by decide +kernel))).2.2.1

private theorem ec59007_1931_1_340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_73 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) ec59007_1931_1_78)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) ec59007_1931_1_78)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_73 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_73 p) → @LE.le Real Real.instLE (ec59007_1931_1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) ec59007_1931_1_78) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_133 p ec59007_1931_1_78 ((by decide +kernel))).2

private theorem ec59007_1931_1_341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_68 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_68 p) ec59007_1931_1_75)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_68 p) ec59007_1931_1_75)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_68 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_68 p) → @LE.le Real Real.instLE (ec59007_1931_1_68 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_68 p) ec59007_1931_1_75) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_117 p ec59007_1931_1_75 ((by decide +kernel))).2

private theorem ec59007_1931_1_342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_73 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) ec59007_1931_1_72)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) ec59007_1931_1_72)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_73 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_73 p) → @LE.le Real Real.instLE (ec59007_1931_1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) ec59007_1931_1_72) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_133 p ec59007_1931_1_72 ((by decide +kernel))).2

private theorem ec59007_1931_1_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) ec59007_1931_1_78)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_73 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_340 p).2.1

private theorem ec59007_1931_1_347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) ec59007_1931_1_72)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_73 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_342 p).2.1

private theorem ec59007_1931_1_348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_68 p) ec59007_1931_1_75)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_68 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_341 p).2.1

private theorem ec59007_1931_1_349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_68 p) ec59007_1931_1_65)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_68 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_117 p ec59007_1931_1_65 ((by decide +kernel))).2.2.1

private theorem ec59007_1931_1_404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1931_1_401 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1931_1_401 p))) (ec59007_1931_1_401 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_1931_1_401 p)

private theorem ec59007_1931_1_411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1931_1_403 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1931_1_403 p))) (ec59007_1931_1_403 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_1931_1_403 p)

private theorem ec59007_1931_1_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1931_1_403 p))) (ec59007_1931_1_403 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_411 p).2

private theorem ec59007_1931_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1931_1_401 p))) (ec59007_1931_1_401 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_404 p).2

private theorem ec59007_1931_1_425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_1931_1_402 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_402 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_402 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1931_1_402 p))) (And (@LT.lt Real Real.instLT (ec59007_1931_1_402 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec59007_1931_1_402 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_402 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1931_1_402 p))) (@LE.le Real Real.instLE (ec59007_1931_1_402 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec59007_1931_1_402 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec59007_1931_1_402 p)

private theorem ec59007_1931_1_429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_1931_1_402 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_402 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_425 p).1

private theorem ec59007_1931_1_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_381 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) (ec59007_1931_1_381 p) (ec59007_1931_1_51 p)

private theorem ec59007_1931_1_578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_1931_1_571 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_571 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_571 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1931_1_571 p))) (And (@LT.lt Real Real.instLT (ec59007_1931_1_571 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec59007_1931_1_571 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_571 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1931_1_571 p))) (@LE.le Real Real.instLE (ec59007_1931_1_571 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec59007_1931_1_571 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec59007_1931_1_571 p)

private theorem ec59007_1931_1_583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_1931_1_571 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_571 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_578 p).1

private theorem ec59007_1931_1_668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_101 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1931_1_151 (ec59007_1931_1_101 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec59007_1931_1_151 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear_q842 ec59007_1931_1_151 ec59007_1931_1_99 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 ec59007_1931_1_69))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt_q842 ec59007_1931_1_69 (ec59007_1931_1_31 p) (OAI.NumberTheory.ABC.Scale.mstar_pos_q842 (OAI.NumberTheory.ABC.Effective.Params.σ p))).1

private theorem ec59007_1931_1_811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_66 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_747 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_1931_1_66 p) (ec59007_1931_1_747 p) (ec59007_1931_1_92 p)

private theorem ec59007_1931_1_1021 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec59007_1931_1_573 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec59007_1931_1_508 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec59007_1931_1_573 p) (ec59007_1931_1_508 p) Bool.false (nat_lit 1) (nat_lit 0) (ec59007_1931_1_137 (ec59007_1931_1_508 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

private theorem ec59007_1931_1_1211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_573 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_508 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_1931_1_573 p) (ec59007_1931_1_508 p) (ec59007_1931_1_1021 p)

private theorem ec59007_1931_1_1665 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)

private theorem ec59007_1931_1_1667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_814 (ec59007_1931_1_1663 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)

private theorem ec59007_1931_1_1668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)

private theorem ec59007_1931_1_1669 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)

private theorem ec59007_1931_1_1670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1931_1_1666 p)

private theorem ec59007_1931_1_1671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1931_1_1666 p)

private theorem ec59007_1931_1_1672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_1931_1_1666 p)

private theorem ec59007_1931_1_1673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1931_1_1666 p)

private theorem ec59007_1931_1_1674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1931_1_1666 p)

private theorem ec59007_1931_1_1675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1931_1_1666 p)

private theorem ec59007_1931_1_1676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1931_1_1666 p)

private theorem ec59007_1931_1_1677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1931_1_1666 p)

private theorem ec59007_1931_1_1678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1931_1_1666 p)

private theorem ec59007_1931_1_1680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) ec59007_1931_1_99 ec59007_1931_1_829 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_1931_1_99) (Nat.mul n ec59007_1931_1_829) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1671 p ec59007_1931_1_99 ec59007_1931_1_829

private theorem ec59007_1931_1_1681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) ec59007_1931_1_48 ec59007_1931_1_916 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_1931_1_48) (Nat.mul n ec59007_1931_1_916) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1671 p ec59007_1931_1_48 ec59007_1931_1_916

private theorem ec59007_1931_1_1682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) ec59007_1931_1_391 ec59007_1931_1_861 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_1931_1_391) (Nat.mul n ec59007_1931_1_861) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1671 p ec59007_1931_1_391 ec59007_1931_1_861

private theorem ec59007_1931_1_1683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_119 p)) ec59007_1931_1_1135 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec59007_1931_1_119 p))) (Nat.mul n ec59007_1931_1_1135) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1676 p (ec59007_1931_1_119 p) ec59007_1931_1_1135

private theorem ec59007_1931_1_1697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_804 (ec59007_1931_1_1662 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_804 (ec59007_1931_1_343 p) (ec59007_1931_1_1662 p) (ec59007_1931_1_1667 p)

private theorem ec59007_1931_1_1747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_787 (ec59007_1931_1_1661 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_787 (ec59007_1931_1_426 p) (ec59007_1931_1_1661 p) (ec59007_1931_1_1697 p)

private theorem ec59007_1931_1_1749 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_426 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_787) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_787 (ec59007_1931_1_426 p) (ec59007_1931_1_1661 p) (ec59007_1931_1_1697 p)

private theorem ec59007_1931_1_1753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1689 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1692 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1689 ec59007_1931_1_1692) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1689 ec59007_1931_1_1692

private theorem ec59007_1931_1_1754 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1689 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1692 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1689 ec59007_1931_1_1692) (Bool.or Bool.true t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1753 p Bool.true

private theorem ec59007_1931_1_1755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1689 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1692 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1689 ec59007_1931_1_1692) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1754 p Bool.true

private theorem ec59007_1931_1_1772 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_168 p) ec59007_1931_1_1155 → @Eq Real (ec59007_1931_1_426 p) (ec59007_1931_1_168 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1153 ec59007_1931_1_1155) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1677 p (ec59007_1931_1_426 p) (ec59007_1931_1_168 p) ec59007_1931_1_1153 ec59007_1931_1_1155 (ec59007_1931_1_1749 p)

private theorem ec59007_1931_1_1784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_782 (ec59007_1931_1_1660 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_782 (ec59007_1931_1_132 p) (ec59007_1931_1_1660 p) (ec59007_1931_1_1747 p)

private theorem ec59007_1931_1_1785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_132 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_782) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_782 (ec59007_1931_1_132 p) (ec59007_1931_1_1660 p) (ec59007_1931_1_1747 p)

private theorem ec59007_1931_1_1786 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_132 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_782) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_782 (ec59007_1931_1_132 p) (ec59007_1931_1_1660 p) (ec59007_1931_1_1747 p)

private theorem ec59007_1931_1_1801 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec59007_1931_1_132 p)) (Nat.mul (nat_lit 6) ec59007_1931_1_1147) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1671 p (ec59007_1931_1_132 p) ec59007_1931_1_1147 (nat_lit 6) (ec59007_1931_1_1786 p)

private theorem ec59007_1931_1_1802 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec59007_1931_1_132 p))) (Nat.mul (nat_lit 10000) ec59007_1931_1_1149) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1676 p (ec59007_1931_1_132 p) ec59007_1931_1_1149 (nat_lit 10000) (ec59007_1931_1_1785 p)

private theorem ec59007_1931_1_1815 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_427 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_769) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_769 (ec59007_1931_1_427 p) (ec59007_1931_1_1659 p) (ec59007_1931_1_1784 p)

private theorem ec59007_1931_1_1816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_769 (ec59007_1931_1_1659 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_769 (ec59007_1931_1_427 p) (ec59007_1931_1_1659 p) (ec59007_1931_1_1784 p)

private theorem ec59007_1931_1_1821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_427 p) ec59007_1931_1_1141 → @Eq Real (ec59007_1931_1_427 p) (ec59007_1931_1_192 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1152 ec59007_1931_1_1141) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1678 p (ec59007_1931_1_192 p) (ec59007_1931_1_427 p) ec59007_1931_1_1152 ec59007_1931_1_1141 (ec59007_1931_1_1802 p)

private theorem ec59007_1931_1_1836 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_760 (ec59007_1931_1_1657 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_760 (ec59007_1931_1_119 p) (ec59007_1931_1_1657 p) (ec59007_1931_1_1816 p)

private theorem ec59007_1931_1_1837 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_119 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_760) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_760 (ec59007_1931_1_119 p) (ec59007_1931_1_1657 p) (ec59007_1931_1_1816 p)

private theorem ec59007_1931_1_1838 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_119 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_760) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_760 (ec59007_1931_1_119 p) (ec59007_1931_1_1657 p) (ec59007_1931_1_1816 p)

private theorem ec59007_1931_1_1847 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec59007_1931_1_119 p))) (Nat.mul (nat_lit 3) ec59007_1931_1_1135) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1683 p (nat_lit 3) (ec59007_1931_1_1837 p)

private theorem ec59007_1931_1_1848 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_1931_1_119 p))) (Nat.mul (nat_lit 300) ec59007_1931_1_1135) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1683 p (nat_lit 300) (ec59007_1931_1_1837 p)

private theorem ec59007_1931_1_1853 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_422 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_750) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_750 (ec59007_1931_1_422 p) (ec59007_1931_1_1656 p) (ec59007_1931_1_1836 p)

private theorem ec59007_1931_1_1855 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_750 (ec59007_1931_1_1656 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_750 (ec59007_1931_1_422 p) (ec59007_1931_1_1656 p) (ec59007_1931_1_1836 p)

private theorem ec59007_1931_1_1861 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_423 p) ec59007_1931_1_932 → @Eq Real (ec59007_1931_1_423 p) (ec59007_1931_1_207 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1143 ec59007_1931_1_932) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1678 p (ec59007_1931_1_207 p) (ec59007_1931_1_423 p) ec59007_1931_1_1143 ec59007_1931_1_932 (ec59007_1931_1_1847 p)

private theorem ec59007_1931_1_1862 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_422 p) ec59007_1931_1_1129 → @Eq Real (ec59007_1931_1_422 p) (ec59007_1931_1_176 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1144 ec59007_1931_1_1129) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1678 p (ec59007_1931_1_176 p) (ec59007_1931_1_422 p) ec59007_1931_1_1144 ec59007_1931_1_1129 (ec59007_1931_1_1848 p)

private theorem ec59007_1931_1_1875 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_426 p) (ec59007_1931_1_168 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1153 ec59007_1931_1_1155) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1772 p (ec59007_1931_1_1801 p)

private theorem ec59007_1931_1_1876 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1153 ec59007_1931_1_1155) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1875 p (ec59007_1931_1_348 p)

private theorem ec59007_1931_1_1881 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_741 (ec59007_1931_1_1652 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_741 (ec59007_1931_1_549 p) (ec59007_1931_1_1652 p) (ec59007_1931_1_1855 p)

private theorem ec59007_1931_1_1891 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_1931_1_1403) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1403 Bool.false (nat_lit 3276799) (ec59007_1931_1_1876 p)

private theorem ec59007_1931_1_1907 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_716 (ec59007_1931_1_1620 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_716 (ec59007_1931_1_947 p) (ec59007_1931_1_1620 p) (ec59007_1931_1_1881 p)

private theorem ec59007_1931_1_1913 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1469 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1405 ec59007_1931_1_1469) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1405 ec59007_1931_1_1469 Bool.false Bool.false (ec59007_1931_1_1891 p)

private theorem ec59007_1931_1_1930 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_705 (ec59007_1931_1_1612 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_705 (ec59007_1931_1_1106 p) (ec59007_1931_1_1612 p) (ec59007_1931_1_1907 p)

private theorem ec59007_1931_1_1932 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_427 p) (ec59007_1931_1_192 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1152 ec59007_1931_1_1141) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1821 p (ec59007_1931_1_1815 p)

private theorem ec59007_1931_1_1933 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1152 ec59007_1931_1_1141) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1932 p (ec59007_1931_1_349 p)

private theorem ec59007_1931_1_1943 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 18253396259635199)) ec59007_1931_1_1397) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1397 Bool.false (nat_lit 18253396259635199) (ec59007_1931_1_1933 p)

private theorem ec59007_1931_1_1952 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_698 (ec59007_1931_1_1606 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_698 (ec59007_1931_1_393 p) (ec59007_1931_1_1606 p) (ec59007_1931_1_1930 p)

private theorem ec59007_1931_1_1954 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_393 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_698) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_698 (ec59007_1931_1_393 p) (ec59007_1931_1_1606 p) (ec59007_1931_1_1930 p)

private theorem ec59007_1931_1_1969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_695 (ec59007_1931_1_1603 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_695 (ec59007_1931_1_58 p) (ec59007_1931_1_1603 p) (ec59007_1931_1_1952 p)

private theorem ec59007_1931_1_1970 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_58 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_695) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_695 (ec59007_1931_1_58 p) (ec59007_1931_1_1603 p) (ec59007_1931_1_1952 p)

private theorem ec59007_1931_1_1971 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_58 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_695) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_695 (ec59007_1931_1_58 p) (ec59007_1931_1_1603 p) (ec59007_1931_1_1952 p)

private theorem ec59007_1931_1_1980 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 21) (ec59007_1931_1_58 p)) (Nat.mul (nat_lit 21) ec59007_1931_1_1104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1671 p (ec59007_1931_1_58 p) ec59007_1931_1_1104 (nat_lit 21) (ec59007_1931_1_1971 p)

private theorem ec59007_1931_1_1983 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_119 p) ec59007_1931_1_1137 → @Eq Real (ec59007_1931_1_58 p) (ec59007_1931_1_119 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1105 ec59007_1931_1_1137) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1677 p (ec59007_1931_1_58 p) (ec59007_1931_1_119 p) ec59007_1931_1_1105 ec59007_1931_1_1137 (ec59007_1931_1_1970 p)

private theorem ec59007_1931_1_1988 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_687 (ec59007_1931_1_1598 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_687 (ec59007_1931_1_399 p) (ec59007_1931_1_1598 p) (ec59007_1931_1_1969 p)

private theorem ec59007_1931_1_1989 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_399 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_687) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_687 (ec59007_1931_1_399 p) (ec59007_1931_1_1598 p) (ec59007_1931_1_1969 p)

private theorem ec59007_1931_1_2006 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 21) (ec59007_1931_1_58 p)) ec59007_1931_1_1107 → @Eq Real (ec59007_1931_1_399 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 21) (ec59007_1931_1_58 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1096 ec59007_1931_1_1107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1677 p (ec59007_1931_1_399 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 21) (ec59007_1931_1_58 p)) ec59007_1931_1_1096 ec59007_1931_1_1107 (ec59007_1931_1_1989 p)

private theorem ec59007_1931_1_2008 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_685 (ec59007_1931_1_1594 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_685 (ec59007_1931_1_170 p) (ec59007_1931_1_1594 p) (ec59007_1931_1_1988 p)

private theorem ec59007_1931_1_2025 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_422 p) (ec59007_1931_1_176 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1144 ec59007_1931_1_1129) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1862 p (ec59007_1931_1_1853 p)

private theorem ec59007_1931_1_2026 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1144 ec59007_1931_1_1129) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2025 p (ec59007_1931_1_346 p)

private theorem ec59007_1931_1_2031 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_677 (ec59007_1931_1_1590 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_677 (ec59007_1931_1_124 p) (ec59007_1931_1_1590 p) (ec59007_1931_1_2008 p)

private theorem ec59007_1931_1_2044 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 196607)) ec59007_1931_1_1391) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1391 Bool.false (nat_lit 196607) (ec59007_1931_1_2026 p)

private theorem ec59007_1931_1_2058 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_667 (ec59007_1931_1_1584 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_667 (ec59007_1931_1_692 p) (ec59007_1931_1_1584 p) (ec59007_1931_1_2031 p)

private theorem ec59007_1931_1_2059 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1401 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1394 ec59007_1931_1_1401) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1394 ec59007_1931_1_1401 Bool.false Bool.false (ec59007_1931_1_2044 p)

private theorem ec59007_1931_1_2077 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_754 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_661) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_661 (ec59007_1931_1_754 p) (ec59007_1931_1_1577 p) (ec59007_1931_1_2058 p)

private theorem ec59007_1931_1_2079 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_661 (ec59007_1931_1_1577 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_661 (ec59007_1931_1_754 p) (ec59007_1931_1_1577 p) (ec59007_1931_1_2058 p)

private theorem ec59007_1931_1_2098 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_638 (ec59007_1931_1_1575 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_638 (ec59007_1931_1_395 p) (ec59007_1931_1_1575 p) (ec59007_1931_1_2079 p)

private theorem ec59007_1931_1_2099 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_395 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_638) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_638 (ec59007_1931_1_395 p) (ec59007_1931_1_1575 p) (ec59007_1931_1_2079 p)

private theorem ec59007_1931_1_2109 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_110 p) ec59007_1931_1_1082 → @Eq Real (ec59007_1931_1_395 p) (ec59007_1931_1_110 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1080 ec59007_1931_1_1082) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1677 p (ec59007_1931_1_395 p) (ec59007_1931_1_110 p) ec59007_1931_1_1080 ec59007_1931_1_1082 (ec59007_1931_1_2099 p)

private theorem ec59007_1931_1_2121 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_45 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_619) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_619 (ec59007_1931_1_45 p) (ec59007_1931_1_1572 p) (ec59007_1931_1_2098 p)

private theorem ec59007_1931_1_2122 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_619 (ec59007_1931_1_1572 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_619 (ec59007_1931_1_45 p) (ec59007_1931_1_1572 p) (ec59007_1931_1_2098 p)

private theorem ec59007_1931_1_2123 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_45 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_619) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_619 (ec59007_1931_1_45 p) (ec59007_1931_1_1572 p) (ec59007_1931_1_2098 p)

private theorem ec59007_1931_1_2136 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec59007_1931_1_45 p)) (Nat.mul (nat_lit 4) ec59007_1931_1_1077) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1671 p (ec59007_1931_1_45 p) ec59007_1931_1_1077 (nat_lit 4) (ec59007_1931_1_2121 p)

private theorem ec59007_1931_1_2137 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 90) (ec59007_1931_1_45 p))) (Nat.mul (nat_lit 90) ec59007_1931_1_1078) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1676 p (ec59007_1931_1_45 p) ec59007_1931_1_1078 (nat_lit 90) (ec59007_1931_1_2123 p)

private theorem ec59007_1931_1_2138 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_58 p) (ec59007_1931_1_119 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1105 ec59007_1931_1_1137) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1983 p (ec59007_1931_1_1838 p)

private theorem ec59007_1931_1_2139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1105 ec59007_1931_1_1137) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2138 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_1931_1_23 p) (ec59007_1931_1_73 p) (ec59007_1931_1_86 p).2.1)

private theorem ec59007_1931_1_2140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_44 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_604) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_604 (ec59007_1931_1_44 p) (ec59007_1931_1_1568 p) (ec59007_1931_1_2122 p)

private theorem ec59007_1931_1_2141 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_44 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_604) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_604 (ec59007_1931_1_44 p) (ec59007_1931_1_1568 p) (ec59007_1931_1_2122 p)

private theorem ec59007_1931_1_2142 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_604 (ec59007_1931_1_1568 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_604 (ec59007_1931_1_44 p) (ec59007_1931_1_1568 p) (ec59007_1931_1_2122 p)

private theorem ec59007_1931_1_2156 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_393 p) ec59007_1931_1_1108 → @Eq Real (ec59007_1931_1_393 p) (ec59007_1931_1_113 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1079 ec59007_1931_1_1108) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1678 p (ec59007_1931_1_113 p) (ec59007_1931_1_393 p) ec59007_1931_1_1079 ec59007_1931_1_1108 (ec59007_1931_1_2137 p)

private theorem ec59007_1931_1_2162 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 68812799)) ec59007_1931_1_1374) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1374 Bool.false (nat_lit 68812799) (ec59007_1931_1_2139 p)

private theorem ec59007_1931_1_2170 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec59007_1931_1_44 p))) (Nat.mul (nat_lit 1000) ec59007_1931_1_1073) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1676 p (ec59007_1931_1_44 p) ec59007_1931_1_1073 (nat_lit 1000) (ec59007_1931_1_2141 p)

private theorem ec59007_1931_1_2172 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_595 (ec59007_1931_1_1561 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_595 (ec59007_1931_1_634 p) (ec59007_1931_1_1561 p) (ec59007_1931_1_2142 p)

private theorem ec59007_1931_1_2186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1475 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1378 ec59007_1931_1_1475) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1378 ec59007_1931_1_1475 Bool.false Bool.false (ec59007_1931_1_2162 p)

private theorem ec59007_1931_1_2187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_394 p) ec59007_1931_1_1065 → @Eq Real (ec59007_1931_1_394 p) (ec59007_1931_1_94 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1076 ec59007_1931_1_1065) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1678 p (ec59007_1931_1_94 p) (ec59007_1931_1_394 p) ec59007_1931_1_1076 ec59007_1931_1_1065 (ec59007_1931_1_2170 p)

private theorem ec59007_1931_1_2202 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_580 (ec59007_1931_1_1557 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_580 (ec59007_1931_1_394 p) (ec59007_1931_1_1557 p) (ec59007_1931_1_2172 p)

private theorem ec59007_1931_1_2203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_580) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_580 (ec59007_1931_1_394 p) (ec59007_1931_1_1557 p) (ec59007_1931_1_2172 p)

private theorem ec59007_1931_1_2204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_394 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_580) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_580 (ec59007_1931_1_394 p) (ec59007_1931_1_1557 p) (ec59007_1931_1_2172 p)

private theorem ec59007_1931_1_2228 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_45 p) ec59007_1931_1_1077 → @Eq Real (ec59007_1931_1_45 p) (ec59007_1931_1_394 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1062 ec59007_1931_1_1077) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1678 p (ec59007_1931_1_394 p) (ec59007_1931_1_45 p) ec59007_1931_1_1062 ec59007_1931_1_1077 (ec59007_1931_1_2203 p)

private theorem ec59007_1931_1_2238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_570 (ec59007_1931_1_1553 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_570 (ec59007_1931_1_403 p) (ec59007_1931_1_1553 p) (ec59007_1931_1_2202 p)

private theorem ec59007_1931_1_2239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_403 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_570) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_570 (ec59007_1931_1_403 p) (ec59007_1931_1_1553 p) (ec59007_1931_1_2202 p)

private theorem ec59007_1931_1_2253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_445 p) ec59007_1931_1_1043 → @Eq Real (ec59007_1931_1_445 p) (ec59007_1931_1_403 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1055 ec59007_1931_1_1043) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1678 p (ec59007_1931_1_403 p) (ec59007_1931_1_445 p) ec59007_1931_1_1055 ec59007_1931_1_1043 (ec59007_1931_1_2239 p)

private theorem ec59007_1931_1_2256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_566 (ec59007_1931_1_1547 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_566 (ec59007_1931_1_445 p) (ec59007_1931_1_1547 p) (ec59007_1931_1_2238 p)

private theorem ec59007_1931_1_2257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_445 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_566) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_566 (ec59007_1931_1_445 p) (ec59007_1931_1_1547 p) (ec59007_1931_1_2238 p)

private theorem ec59007_1931_1_2273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_553 (ec59007_1931_1_1536 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_553 (ec59007_1931_1_401 p) (ec59007_1931_1_1536 p) (ec59007_1931_1_2256 p)

private theorem ec59007_1931_1_2274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_401 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_553) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_553 (ec59007_1931_1_401 p) (ec59007_1931_1_1536 p) (ec59007_1931_1_2256 p)

private theorem ec59007_1931_1_2284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_432 p) ec59007_1931_1_1019 → @Eq Real (ec59007_1931_1_432 p) (ec59007_1931_1_401 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1032 ec59007_1931_1_1019) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1678 p (ec59007_1931_1_401 p) (ec59007_1931_1_432 p) ec59007_1931_1_1032 ec59007_1931_1_1019 (ec59007_1931_1_2274 p)

private theorem ec59007_1931_1_2287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_547 (ec59007_1931_1_1530 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_547 (ec59007_1931_1_432 p) (ec59007_1931_1_1530 p) (ec59007_1931_1_2273 p)

private theorem ec59007_1931_1_2289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_547) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_547 (ec59007_1931_1_432 p) (ec59007_1931_1_1530 p) (ec59007_1931_1_2273 p)

private theorem ec59007_1931_1_2296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_162 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_532) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_532 (ec59007_1931_1_162 p) (ec59007_1931_1_1524 p) (ec59007_1931_1_2287 p)

private theorem ec59007_1931_1_2298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_532 (ec59007_1931_1_1524 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_532 (ec59007_1931_1_162 p) (ec59007_1931_1_1524 p) (ec59007_1931_1_2287 p)

private theorem ec59007_1931_1_2312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_44 p) ec59007_1931_1_1074 → @LE.le Real Real.instLE (ec59007_1931_1_162 p) (ec59007_1931_1_44 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1015 ec59007_1931_1_1074) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1673 p (ec59007_1931_1_162 p) (ec59007_1931_1_44 p) ec59007_1931_1_1015 ec59007_1931_1_1074 (ec59007_1931_1_2296 p)

private theorem ec59007_1931_1_2315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_522 (ec59007_1931_1_1522 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_522 ec59007_1931_1_41 (ec59007_1931_1_1522 p) (ec59007_1931_1_2298 p)

private theorem ec59007_1931_1_2324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_507 (ec59007_1931_1_1517 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_507 ec59007_1931_1_42 (ec59007_1931_1_1517 p) (ec59007_1931_1_2315 p)

private theorem ec59007_1931_1_2334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_399 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 21) (ec59007_1931_1_58 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1096 ec59007_1931_1_1107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2006 p (ec59007_1931_1_1980 p)

private theorem ec59007_1931_1_2335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1096 ec59007_1931_1_1107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2334 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_1931_1_23 p) ec59007_1931_1_64 ((by decide +kernel))).2.2.1

private theorem ec59007_1931_1_2341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_497 (ec59007_1931_1_1509 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_497 (ec59007_1931_1_503 p) (ec59007_1931_1_1509 p) (ec59007_1931_1_2324 p)

private theorem ec59007_1931_1_2346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1394 ec59007_1931_1_1401) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2059 p (ec59007_1931_1_1943 p)

private theorem ec59007_1931_1_2349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_1931_1_1362) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1362 Bool.false (nat_lit 3276799) (ec59007_1931_1_2335 p)

private theorem ec59007_1931_1_2360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_487 (ec59007_1931_1_1500 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_487 ec59007_1931_1_55 (ec59007_1931_1_1500 p) (ec59007_1931_1_2341 p)

private theorem ec59007_1931_1_2361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) ec59007_1931_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_487) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_487 ec59007_1931_1_55 (ec59007_1931_1_1500 p) (ec59007_1931_1_2341 p)

private theorem ec59007_1931_1_2368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_524 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_470) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_470 (ec59007_1931_1_524 p) (ec59007_1931_1_1485 p) (ec59007_1931_1_2360 p)

private theorem ec59007_1931_1_2370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_470 (ec59007_1931_1_1485 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_470 (ec59007_1931_1_524 p) (ec59007_1931_1_1485 p) (ec59007_1931_1_2360 p)

private theorem ec59007_1931_1_2376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_585 p) ec59007_1931_1_944 → @Eq Real (ec59007_1931_1_585 p) (ec59007_1931_1_524 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_975 ec59007_1931_1_944) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1678 p (ec59007_1931_1_524 p) (ec59007_1931_1_585 p) ec59007_1931_1_975 ec59007_1931_1_944 (ec59007_1931_1_2368 p)

private theorem ec59007_1931_1_2378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_450 (ec59007_1931_1_1477 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_450 ec59007_1931_1_56 (ec59007_1931_1_1477 p) (ec59007_1931_1_2370 p)

private theorem ec59007_1931_1_2379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_450) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_450 ec59007_1931_1_56 (ec59007_1931_1_1477 p) (ec59007_1931_1_2370 p)

private theorem ec59007_1931_1_2386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_115 ec59007_1931_1_55) ec59007_1931_1_1252 → @Eq Real ec59007_1931_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_115 ec59007_1931_1_55) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_961 ec59007_1931_1_1252) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1677 p ec59007_1931_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_115 ec59007_1931_1_55) ec59007_1931_1_961 ec59007_1931_1_1252 (ec59007_1931_1_2379 p)

private theorem ec59007_1931_1_2388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_439 (ec59007_1931_1_1465 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_439 (ec59007_1931_1_383 p) (ec59007_1931_1_1465 p) (ec59007_1931_1_2378 p)

private theorem ec59007_1931_1_2399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_410 (ec59007_1931_1_1446 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_410 (ec59007_1931_1_585 p) (ec59007_1931_1_1446 p) (ec59007_1931_1_2388 p)

private theorem ec59007_1931_1_2400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_585 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_410) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_410 (ec59007_1931_1_585 p) (ec59007_1931_1_1446 p) (ec59007_1931_1_2388 p)

private theorem ec59007_1931_1_2401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_585 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_410) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_410 (ec59007_1931_1_585 p) (ec59007_1931_1_1446 p) (ec59007_1931_1_2388 p)

private theorem ec59007_1931_1_2408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_423 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_398) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_398 (ec59007_1931_1_423 p) (ec59007_1931_1_1426 p) (ec59007_1931_1_2399 p)

private theorem ec59007_1931_1_2409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_423 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_398) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_398 (ec59007_1931_1_423 p) (ec59007_1931_1_1426 p) (ec59007_1931_1_2399 p)

private theorem ec59007_1931_1_2410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_398 (ec59007_1931_1_1426 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_398 (ec59007_1931_1_423 p) (ec59007_1931_1_1426 p) (ec59007_1931_1_2399 p)

private theorem ec59007_1931_1_2411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_393 p) (ec59007_1931_1_113 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1079 ec59007_1931_1_1108) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2156 p (ec59007_1931_1_1954 p)

private theorem ec59007_1931_1_2412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1079 ec59007_1931_1_1108) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2411 p (ec59007_1931_1_314 p)

private theorem ec59007_1931_1_2419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) ec59007_1931_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_374) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_374 ec59007_1931_1_52 (ec59007_1931_1_1410 p) (ec59007_1931_1_2410 p)

private theorem ec59007_1931_1_2420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_374) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_374 ec59007_1931_1_52 (ec59007_1931_1_1410 p) (ec59007_1931_1_2410 p)

private theorem ec59007_1931_1_2421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_374 (ec59007_1931_1_1410 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_374 ec59007_1931_1_52 (ec59007_1931_1_1410 p) (ec59007_1931_1_2410 p)

private theorem ec59007_1931_1_2422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_1931_1_1346) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1346 Bool.false (nat_lit 3276799) (ec59007_1931_1_2412 p)

private theorem ec59007_1931_1_2429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_1931_1_52)) (Nat.mul (nat_lit 256) ec59007_1931_1_929) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1676 p ec59007_1931_1_52 ec59007_1931_1_929 (nat_lit 256) (ec59007_1931_1_2420 p)

private theorem ec59007_1931_1_2431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) ec59007_1931_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_363) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_363 ec59007_1931_1_48 (ec59007_1931_1_1392 p) (ec59007_1931_1_2421 p)

private theorem ec59007_1931_1_2432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_363 (ec59007_1931_1_1392 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_363 ec59007_1931_1_48 (ec59007_1931_1_1392 p) (ec59007_1931_1_2421 p)

private theorem ec59007_1931_1_2433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_363) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_363 ec59007_1931_1_48 (ec59007_1931_1_1392 p) (ec59007_1931_1_2421 p)

private theorem ec59007_1931_1_2436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1510 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1351 ec59007_1931_1_1510) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1351 ec59007_1931_1_1510 Bool.false Bool.false (ec59007_1931_1_2422 p)

private theorem ec59007_1931_1_2442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec59007_1931_1_391) ec59007_1931_1_869 → @LE.le Real Real.instLE ec59007_1931_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec59007_1931_1_391) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_931 ec59007_1931_1_869) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1673 p ec59007_1931_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec59007_1931_1_391) ec59007_1931_1_931 ec59007_1931_1_869 (ec59007_1931_1_2429 p)

private theorem ec59007_1931_1_2443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec59007_1931_1_48) (Nat.mul (nat_lit 2) ec59007_1931_1_916) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1681 p (nat_lit 2) (ec59007_1931_1_2431 p)

private theorem ec59007_1931_1_2444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec59007_1931_1_48) (Nat.mul (nat_lit 1) ec59007_1931_1_916) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1681 p (nat_lit 1) (ec59007_1931_1_2431 p)

private theorem ec59007_1931_1_2446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) ec59007_1931_1_391 ec59007_1931_1_861 → @Eq Real ec59007_1931_1_48 ec59007_1931_1_391 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_912 ec59007_1931_1_861) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1677 p ec59007_1931_1_48 ec59007_1931_1_391 ec59007_1931_1_912 ec59007_1931_1_861 (ec59007_1931_1_2433 p)

private theorem ec59007_1931_1_2448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_333 (ec59007_1931_1_1363 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_333 (ec59007_1931_1_116 p) (ec59007_1931_1_1363 p) (ec59007_1931_1_2432 p)

private theorem ec59007_1931_1_2449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_116 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_333) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_333 (ec59007_1931_1_116 p) (ec59007_1931_1_1363 p) (ec59007_1931_1_2432 p)

private theorem ec59007_1931_1_2460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) ec59007_1931_1_52 ec59007_1931_1_924 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_106 ec59007_1931_1_52) (Nat.add ec59007_1931_1_925 ec59007_1931_1_924) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1672 p ec59007_1931_1_106 ec59007_1931_1_52 ec59007_1931_1_925 ec59007_1931_1_924 (ec59007_1931_1_2444 p)

private theorem ec59007_1931_1_2461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) ec59007_1931_1_55 ec59007_1931_1_980 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_115 ec59007_1931_1_55) (Nat.add ec59007_1931_1_922 ec59007_1931_1_980) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1672 p ec59007_1931_1_115 ec59007_1931_1_55 ec59007_1931_1_922 ec59007_1931_1_980 (ec59007_1931_1_2443 p)

private theorem ec59007_1931_1_2464 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_599 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_286) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_286 (ec59007_1931_1_599 p) (ec59007_1931_1_1290 p) (ec59007_1931_1_2448 p)

private theorem ec59007_1931_1_2466 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_286 (ec59007_1931_1_1290 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_286 (ec59007_1931_1_599 p) (ec59007_1931_1_1290 p) (ec59007_1931_1_2448 p)

private theorem ec59007_1931_1_2467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_754 p) ec59007_1931_1_1083 → @Eq Real (ec59007_1931_1_116 p) (ec59007_1931_1_754 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_905 ec59007_1931_1_1083) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1677 p (ec59007_1931_1_116 p) (ec59007_1931_1_754 p) ec59007_1931_1_905 ec59007_1931_1_1083 (ec59007_1931_1_2449 p)

private theorem ec59007_1931_1_2472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_263 (ec59007_1931_1_1176 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_263 (ec59007_1931_1_567 p) (ec59007_1931_1_1176 p) (ec59007_1931_1_2466 p)

private theorem ec59007_1931_1_2475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_592 p) ec59007_1931_1_943 → @Eq Real (ec59007_1931_1_599 p) (ec59007_1931_1_592 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_901 ec59007_1931_1_943) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1677 p (ec59007_1931_1_599 p) (ec59007_1931_1_592 p) ec59007_1931_1_901 ec59007_1931_1_943 (ec59007_1931_1_2464 p)

private theorem ec59007_1931_1_2486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_199 (ec59007_1931_1_774 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_199 (ec59007_1931_1_883 p) (ec59007_1931_1_774 p) (ec59007_1931_1_2472 p)

private theorem ec59007_1931_1_2496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_391) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_125 ec59007_1931_1_391 (ec59007_1931_1_608 p) (ec59007_1931_1_2486 p)

private theorem ec59007_1931_1_2497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_125 (ec59007_1931_1_608 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_125 ec59007_1931_1_391 (ec59007_1931_1_608 p) (ec59007_1931_1_2486 p)

private theorem ec59007_1931_1_2498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) ec59007_1931_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_125 ec59007_1931_1_391 (ec59007_1931_1_608 p) (ec59007_1931_1_2486 p)

private theorem ec59007_1931_1_2506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_452 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_70) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_70 (ec59007_1931_1_452 p) ec59007_1931_1_389 (ec59007_1931_1_2497 p)

private theorem ec59007_1931_1_2508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_70 ec59007_1931_1_389 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_70 (ec59007_1931_1_452 p) ec59007_1931_1_389 (ec59007_1931_1_2497 p)

private theorem ec59007_1931_1_2510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_1931_1_391)) (Nat.mul (nat_lit 100) ec59007_1931_1_862) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1676 p ec59007_1931_1_391 ec59007_1931_1_862 (nat_lit 100) (ec59007_1931_1_2496 p)

private theorem ec59007_1931_1_2512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec59007_1931_1_391) (Nat.mul (nat_lit 595) ec59007_1931_1_861) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1682 p (nat_lit 595) (ec59007_1931_1_2498 p)

private theorem ec59007_1931_1_2513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_11 ec59007_1931_1_249 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_11 ec59007_1931_1_46 ec59007_1931_1_249 (ec59007_1931_1_2508 p)

private theorem ec59007_1931_1_2514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_11) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_11 ec59007_1931_1_46 ec59007_1931_1_249 (ec59007_1931_1_2508 p)

private theorem ec59007_1931_1_2516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_446 p) ec59007_1931_1_930 → @Eq Real (ec59007_1931_1_452 p) (ec59007_1931_1_446 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_859 ec59007_1931_1_930) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1677 p (ec59007_1931_1_452 p) (ec59007_1931_1_446 p) ec59007_1931_1_859 ec59007_1931_1_930 (ec59007_1931_1_2506 p)

private theorem ec59007_1931_1_2517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) ec59007_1931_1_164 ec59007_1931_1_839 → @LT.lt Real Real.instLT ec59007_1931_1_409 ec59007_1931_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_873 ec59007_1931_1_839) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1675 p ec59007_1931_1_409 ec59007_1931_1_164 ec59007_1931_1_873 ec59007_1931_1_839 (ec59007_1931_1_2510 p)

private theorem ec59007_1931_1_2524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) ec59007_1931_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13468629171098458153212866553412075632640)) (ec59007_1931_1_2513 p)

private theorem ec59007_1931_1_2527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) ec59007_1931_1_239 ec59007_1931_1_1226 → @Eq Real ec59007_1931_1_46 ec59007_1931_1_239 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_836 ec59007_1931_1_1226) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1677 p ec59007_1931_1_46 ec59007_1931_1_239 ec59007_1931_1_836 ec59007_1931_1_1226 (ec59007_1931_1_2514 p)

private theorem ec59007_1931_1_2529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_395 p) (ec59007_1931_1_110 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1080 ec59007_1931_1_1082) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2109 p (ec59007_1931_1_2136 p)

private theorem ec59007_1931_1_2530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1080 ec59007_1931_1_1082) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2529 p (ec59007_1931_1_316 p)

private theorem ec59007_1931_1_2538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec59007_1931_1_99) (Nat.mul (nat_lit 70) ec59007_1931_1_829) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1680 p (nat_lit 70) (ec59007_1931_1_2524 p)

private theorem ec59007_1931_1_2539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_1931_1_1327) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1327 Bool.false (nat_lit 3276799) (ec59007_1931_1_2530 p)

private theorem ec59007_1931_1_2546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1931_1_99 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add (nat_lit 0) ec59007_1931_1_829) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1675 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1931_1_99 (nat_lit 0) ec59007_1931_1_829 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1931_1_1666 p)) (ec59007_1931_1_2524 p)

private theorem ec59007_1931_1_2547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add (nat_lit 0) ec59007_1931_1_829) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2546 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec59007_1931_1_2549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_423 p) (ec59007_1931_1_207 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1143 ec59007_1931_1_932) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1861 p (ec59007_1931_1_2409 p)

private theorem ec59007_1931_1_2550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1143 ec59007_1931_1_932) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2549 p (ec59007_1931_1_347 p)

private theorem ec59007_1931_1_2555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1366 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1330 ec59007_1931_1_1366) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1330 ec59007_1931_1_1366 Bool.false Bool.false (ec59007_1931_1_2539 p)

private theorem ec59007_1931_1_2558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 3367157292774614537755304441991103083263)) ec59007_1931_1_840) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_840 Bool.true (nat_lit 3367157292774614537755304441991103083263) (ec59007_1931_1_2547 p)

private theorem ec59007_1931_1_2559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_1931_1_1321) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1321 Bool.false (nat_lit 3276799) (ec59007_1931_1_2550 p)

private theorem ec59007_1931_1_2565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1486 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1324 ec59007_1931_1_1486) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1324 ec59007_1931_1_1486 Bool.false Bool.false (ec59007_1931_1_2559 p)

private theorem ec59007_1931_1_2566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_45 p) (ec59007_1931_1_394 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1062 ec59007_1931_1_1077) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2228 p (ec59007_1931_1_2121 p)

private theorem ec59007_1931_1_2567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1062 ec59007_1931_1_1077) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2566 p (ec59007_1931_1_458 p)

private theorem ec59007_1931_1_2569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 278527999)) ec59007_1931_1_1319) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1319 Bool.false (nat_lit 278527999) (ec59007_1931_1_2567 p)

private theorem ec59007_1931_1_2573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1293 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1323 ec59007_1931_1_1293) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1323 ec59007_1931_1_1293 Bool.false Bool.false (ec59007_1931_1_2569 p)

private theorem ec59007_1931_1_2575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_394 p) (ec59007_1931_1_94 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1076 ec59007_1931_1_1065) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2187 p (ec59007_1931_1_2204 p)

private theorem ec59007_1931_1_2576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1076 ec59007_1931_1_1065) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2575 p (ec59007_1931_1_315 p)

private theorem ec59007_1931_1_2585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 278527999)) ec59007_1931_1_1320) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1320 Bool.false (nat_lit 278527999) (ec59007_1931_1_2576 p)

private theorem ec59007_1931_1_2595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1491 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1322 ec59007_1931_1_1491) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1322 ec59007_1931_1_1491 Bool.false Bool.false (ec59007_1931_1_2585 p)

private theorem ec59007_1931_1_2607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_1931_1_162 p) (ec59007_1931_1_44 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1015 ec59007_1931_1_1074) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2312 p (ec59007_1931_1_2140 p)

private theorem ec59007_1931_1_2608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1015 ec59007_1931_1_1074) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2607 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1931_1_101 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (OAI.NumberTheory.ABC.Effective.Price.mstar p) (ec59007_1931_1_668 p))

private theorem ec59007_1931_1_2610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_445 p) (ec59007_1931_1_403 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1055 ec59007_1931_1_1043) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2253 p (ec59007_1931_1_2257 p)

private theorem ec59007_1931_1_2611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1055 ec59007_1931_1_1043) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2610 p (ec59007_1931_1_419 p)

private theorem ec59007_1931_1_2614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_1931_1_1304) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1304 Bool.false (nat_lit 3276799) (ec59007_1931_1_2608 p)

private theorem ec59007_1931_1_2616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 278524723199)) ec59007_1931_1_1305) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1305 Bool.false (nat_lit 278524723199) (ec59007_1931_1_2611 p)

private theorem ec59007_1931_1_2618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_860 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1312 ec59007_1931_1_860) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1312 ec59007_1931_1_860 Bool.false Bool.true (ec59007_1931_1_2614 p)

private theorem ec59007_1931_1_2626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_432 p) (ec59007_1931_1_401 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1032 ec59007_1931_1_1019) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2284 p (ec59007_1931_1_2289 p)

private theorem ec59007_1931_1_2627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1032 ec59007_1931_1_1019) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2626 p (ec59007_1931_1_420 p)

private theorem ec59007_1931_1_2631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 182533962596332339199)) ec59007_1931_1_1296) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1296 Bool.false (nat_lit 182533962596332339199) (ec59007_1931_1_2627 p)

private theorem ec59007_1931_1_2634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1311 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1298 ec59007_1931_1_1311) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1298 ec59007_1931_1_1311 Bool.false Bool.false (ec59007_1931_1_2631 p)

private theorem ec59007_1931_1_2635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_116 p) (ec59007_1931_1_754 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_905 ec59007_1931_1_1083) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2467 p (ec59007_1931_1_2077 p)

private theorem ec59007_1931_1_2636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_905 ec59007_1931_1_1083) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2635 p (ec59007_1931_1_811 p)

private theorem ec59007_1931_1_2637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_1931_1_1291) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1291 Bool.false (nat_lit 3276799) (ec59007_1931_1_2636 p)

private theorem ec59007_1931_1_2662 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_585 p) (ec59007_1931_1_524 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_975 ec59007_1931_1_944) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2376 p (ec59007_1931_1_2401 p)

private theorem ec59007_1931_1_2664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_975 ec59007_1931_1_944) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2662 p (ec59007_1931_1_1211 p)

private theorem ec59007_1931_1_2665 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1351 ec59007_1931_1_1510) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2436 p (ec59007_1931_1_2346 p)

private theorem ec59007_1931_1_2667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_1931_1_1258) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1258 Bool.false (nat_lit 3276799) (ec59007_1931_1_2664 p)

private theorem ec59007_1931_1_2670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1529 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1544 ec59007_1931_1_1529) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1544 ec59007_1931_1_1529 Bool.false Bool.false (ec59007_1931_1_2665 p)

private theorem ec59007_1931_1_2671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1402 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1263 ec59007_1931_1_1402) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1263 ec59007_1931_1_1402 Bool.false Bool.false (ec59007_1931_1_2667 p)

private theorem ec59007_1931_1_2673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_115 ec59007_1931_1_55) (Nat.add ec59007_1931_1_922 ec59007_1931_1_980) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2461 p (ec59007_1931_1_2361 p)

private theorem ec59007_1931_1_2686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_599 p) (ec59007_1931_1_592 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_901 ec59007_1931_1_943) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2475 p (ec59007_1931_1_2400 p)

private theorem ec59007_1931_1_2687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_901 ec59007_1931_1_943) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2686 p (ec59007_1931_1_583 p)

private theorem ec59007_1931_1_2690 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_106 ec59007_1931_1_52) (Nat.add ec59007_1931_1_925 ec59007_1931_1_924) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2460 p (ec59007_1931_1_2419 p)

private theorem ec59007_1931_1_2691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_1931_1_1218) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1218 Bool.false (nat_lit 3276799) (ec59007_1931_1_2687 p)

private theorem ec59007_1931_1_2692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1440 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1231 ec59007_1931_1_1440) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1231 ec59007_1931_1_1440 Bool.false Bool.false (ec59007_1931_1_2691 p)

private theorem ec59007_1931_1_2693 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1330 ec59007_1931_1_1366) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2555 p (ec59007_1931_1_2349 p)

private theorem ec59007_1931_1_2700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_452 p) (ec59007_1931_1_446 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_859 ec59007_1931_1_930) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2516 p (ec59007_1931_1_2408 p)

private theorem ec59007_1931_1_2701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_859 ec59007_1931_1_930) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2700 p (ec59007_1931_1_429 p)

private theorem ec59007_1931_1_2704 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_1931_1_1196) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1196 Bool.false (nat_lit 3276799) (ec59007_1931_1_2701 p)

private theorem ec59007_1931_1_2706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_1931_1_48 ec59007_1931_1_391 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_912 ec59007_1931_1_861) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2446 p (ec59007_1931_1_2498 p)

private theorem ec59007_1931_1_2707 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_912 ec59007_1931_1_861) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2706 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec59007_1931_1_2709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec59007_1931_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec59007_1931_1_391) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_931 ec59007_1931_1_869) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2442 p (ec59007_1931_1_2512 p)

private theorem ec59007_1931_1_2710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_931 ec59007_1931_1_869) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2709 p ec59007_1931_1_273.2

private theorem ec59007_1931_1_2711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 13107199)) ec59007_1931_1_1191) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1191 Bool.false (nat_lit 13107199) (ec59007_1931_1_2707 p)

private theorem ec59007_1931_1_2712 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 38399)) ec59007_1931_1_1204) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1204 Bool.false (nat_lit 38399) (ec59007_1931_1_2710 p)

private theorem ec59007_1931_1_2714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1210 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1199 ec59007_1931_1_1210) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1199 ec59007_1931_1_1210 Bool.false Bool.false (ec59007_1931_1_2711 p)

private theorem ec59007_1931_1_2724 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_1931_1_409 ec59007_1931_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_873 ec59007_1931_1_839) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2517 p (ec59007_1931_1_2538 p)

private theorem ec59007_1931_1_2725 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_873 ec59007_1931_1_839) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2724 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

private theorem ec59007_1931_1_2727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 444287)) ec59007_1931_1_1173) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1173 Bool.true (nat_lit 444287) (ec59007_1931_1_2725 p)

private theorem ec59007_1931_1_2728 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1476 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1178 ec59007_1931_1_1476) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1178 ec59007_1931_1_1476 Bool.true Bool.false (ec59007_1931_1_2727 p)

private theorem ec59007_1931_1_2738 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1312 ec59007_1931_1_860) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2618 p (ec59007_1931_1_2558 p)

private theorem ec59007_1931_1_2741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1515 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1417 ec59007_1931_1_1515) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1417 ec59007_1931_1_1515 Bool.true Bool.true (ec59007_1931_1_2738 p)

private theorem ec59007_1931_1_2743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_1931_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_115 ec59007_1931_1_55) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_961 ec59007_1931_1_1252) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2386 p (ec59007_1931_1_2673 p)

private theorem ec59007_1931_1_2744 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_961 ec59007_1931_1_1252) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2743 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 300) (nat_lit 2) (nat_lit 2) (nat_lit 75) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec59007_1931_1_2745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_1931_1_1398) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1398 Bool.false (nat_lit 3276799) (ec59007_1931_1_2744 p)

private theorem ec59007_1931_1_2746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1323 ec59007_1931_1_1293) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2573 p (ec59007_1931_1_2637 p)

private theorem ec59007_1931_1_2750 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1298 ec59007_1931_1_1311) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2634 p (ec59007_1931_1_2616 p)

private theorem ec59007_1931_1_2754 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_1931_1_46 ec59007_1931_1_239 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_836 ec59007_1931_1_1226) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2527 p (ec59007_1931_1_2690 p)

private theorem ec59007_1931_1_2755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_836 ec59007_1931_1_1226) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2754 p ec59007_1931_1_268

private theorem ec59007_1931_1_2756 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_1931_1_1356) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1356 Bool.false (nat_lit 3276799) (ec59007_1931_1_2755 p)

private theorem ec59007_1931_1_2757 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1202 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1360 ec59007_1931_1_1202) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1360 ec59007_1931_1_1202 Bool.false Bool.false (ec59007_1931_1_2756 p)

private theorem ec59007_1931_1_2765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1322 ec59007_1931_1_1491) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2595 p (ec59007_1931_1_2693 p)

private theorem ec59007_1931_1_2771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1378 ec59007_1931_1_1475) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2186 p (ec59007_1931_1_2750 p)

private theorem ec59007_1931_1_2772 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1531 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1528 ec59007_1931_1_1531) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1528 ec59007_1931_1_1531 Bool.false Bool.false (ec59007_1931_1_2771 p)

private theorem ec59007_1931_1_2779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1199 ec59007_1931_1_1210) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2714 p (ec59007_1931_1_2712 p)

private theorem ec59007_1931_1_2785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1263 ec59007_1931_1_1402) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2671 p (ec59007_1931_1_2745 p)

private theorem ec59007_1931_1_2788 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1178 ec59007_1931_1_1476) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2728 p (ec59007_1931_1_2746 p)

private theorem ec59007_1931_1_2789 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1360 ec59007_1931_1_1202) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2757 p (ec59007_1931_1_2704 p)

private theorem ec59007_1931_1_2792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1405 ec59007_1931_1_1469) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1913 p (ec59007_1931_1_2789 p)

private theorem ec59007_1931_1_2793 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1324 ec59007_1931_1_1486) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2565 p (ec59007_1931_1_2785 p)

private theorem ec59007_1931_1_2794 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1231 ec59007_1931_1_1440) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2692 p (ec59007_1931_1_2779 p)

private theorem ec59007_1931_1_2795 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1527 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1498 ec59007_1931_1_1527) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1498 ec59007_1931_1_1527 Bool.false Bool.false (ec59007_1931_1_2794 p)

private theorem ec59007_1931_1_2798 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1528 ec59007_1931_1_1531) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2772 p (ec59007_1931_1_2765 p)

private theorem ec59007_1931_1_2799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1544 ec59007_1931_1_1529) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2670 p (ec59007_1931_1_2792 p)

private theorem ec59007_1931_1_2800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1576 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1595 ec59007_1931_1_1576) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1595 ec59007_1931_1_1576 Bool.false Bool.false (ec59007_1931_1_2799 p)

private theorem ec59007_1931_1_2805 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1417 ec59007_1931_1_1515) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2741 p (ec59007_1931_1_2788 p)

private theorem ec59007_1931_1_2806 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1589 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1554 ec59007_1931_1_1589) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1554 ec59007_1931_1_1589 Bool.true Bool.false (ec59007_1931_1_2805 p)

private theorem ec59007_1931_1_2815 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1498 ec59007_1931_1_1527) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2795 p (ec59007_1931_1_2793 p)

private theorem ec59007_1931_1_2816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1554 ec59007_1931_1_1589) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2806 p (ec59007_1931_1_2798 p)

private theorem ec59007_1931_1_2817 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1664 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1658 ec59007_1931_1_1664) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1658 ec59007_1931_1_1664 Bool.true Bool.false (ec59007_1931_1_2816 p)

private theorem ec59007_1931_1_2822 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1595 ec59007_1931_1_1576) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2800 p (ec59007_1931_1_2815 p)

private theorem ec59007_1931_1_2823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1658 ec59007_1931_1_1664) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2817 p (ec59007_1931_1_2822 p)

private theorem ec59007_1931_1_2824_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1692 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1689 ec59007_1931_1_1692) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1755 p (ec59007_1931_1_2823 p)

end OAI.NumberTheory.ABC.Effective.Price
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_2824_q842_oai := @OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_2824_q842_oai
