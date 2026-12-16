-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Price.tall_height_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:34:59.528839+00:00
-- url     : https://prove2.me/submissions/e3b3a555-6d9b-4260-bb18-168f51fa3b7a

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
import Theorems.hex_fd.hex_3e.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1470_1_447_q842
import Theorems.hex_c8.hex_23.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3359_q842
import Theorems.hex_50.hex_64.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3395_q842
import Theorems.hex_d9.hex_20.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3580_q842
import Theorems.hex_1e.hex_fa.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3618_q842
import Theorems.hex_0f.hex_bd.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3632_q842
import Theorems.hex_9a.hex_60.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3776_q842
import Theorems.hex_9a.hex_54.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3890_q842
import Theorems.hex_1a.hex_f5.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3891_q842
import Theorems.hex_83.hex_57.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3899_q842
import Theorems.hex_ff.hex_35.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3901_q842
import Theorems.hex_cd.hex_4a.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_3938_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4037_q842
import Theorems.hex_7e.hex_c2.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4045_q842
import Theorems.hex_cd.hex_e5.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4048_q842
import Theorems.hex_30.hex_a0.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4055_q842
import Theorems.hex_d7.hex_17.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4059_q842
import Theorems.hex_1a.hex_d2.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4065_q842
import Theorems.hex_4f.hex_80.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4067_q842
import Theorems.hex_82.hex_5b.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4069_q842
import Theorems.hex_cd.hex_f6.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4071_q842
import Theorems.hex_53.hex_05.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4073_q842
import Theorems.hex_c3.hex_c1.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4076_q842
import Theorems.hex_27.hex_28.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_4077_q842
import Theorems.hex_ca.hex_77.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1512_1_558_q842
import Theorems.hex_e8.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_q842
import Theorems.hex_4a.hex_ed.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_add_q842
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
import Theorems.hex_32.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Project_posLe_q842
import Theorems.hex_f3.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Project_posLt_q842
import Theorems.hex_a4.hex_02.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_q842
import Theorems.hex_b1.hex_5b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_q842
import Theorems.hex_5c.hex_ee.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_4e.hex_eb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_f1.hex_73.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLt_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_77.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842
import Theorems.hex_21.hex_9a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_skipGuard_q842
import Theorems.hex_7c.hex_ae.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_splitGuard_q842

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

private theorem ec59007_1512_1_53 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) y) b → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LE.le Real Real.instLE x y → @LE.le Real Real.instLE a b :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe_q842 (ec59007_1512_1_40 p)

private theorem ec59007_1512_1_55 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec59007_1512_1_58 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (b : Real), (@LE.le Real Real.instLE (ec59007_1512_1_16 p i) b → False) → (@LT.lt Real Real.instLT b (ec59007_1512_1_16 p i) → False) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard_q842 (ec59007_1512_1_16 p i)

private theorem ec59007_1512_1_60 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) y) b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) x y)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) a b) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add_q842 (ec59007_1512_1_40 p)

private theorem ec59007_1512_1_62 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) y) b → @Eq Real x y → @Eq Real a b :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec59007_1512_1_40 p)

private theorem ec59007_1512_1_63 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_49 p).2

private theorem ec59007_1512_1_64 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat) (x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) y) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale_q842 (ec59007_1512_1_40 p)

private theorem ec59007_1512_1_65 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_49 p).1

private theorem ec59007_1512_1_69 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_63 p).1

private theorem ec59007_1512_1_74 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec59007_1512_1_82 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 4)) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 4)) y) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_64 p (nat_lit 4)

private theorem ec59007_1512_1_87 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), (@LE.le Real Real.instLE (ec59007_1512_1_40 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_40 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_1512_1_40 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec59007_1512_1_101 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LE.le Real Real.instLE (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_40 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_40 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_1512_1_40 p)

private theorem ec59007_1512_1_116 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_63 p).2.2.1

private theorem ec59007_1512_1_119 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec59007_1512_1_74 (nat_lit 1)

private theorem ec59007_1512_1_145 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec59007_1512_1_92) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec59007_1512_1_92 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_92 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 20) ec59007_1512_1_92

private theorem ec59007_1512_1_147 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec59007_1512_1_92) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 20) ec59007_1512_1_92

private theorem ec59007_1512_1_154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_91 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LE.le Real Real.instLE (ec59007_1512_1_91 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_1512_1_91 p)

private theorem ec59007_1512_1_165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (ec59007_1512_1_103 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_1512_1_103 p)

private theorem ec59007_1512_1_167 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec59007_1512_1_92), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 s ec59007_1512_1_92 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 20) ec59007_1512_1_92

private theorem ec59007_1512_1_179 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec59007_1512_1_92) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec59007_1512_1_92 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec59007_1512_1_92 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 20) ec59007_1512_1_92 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec59007_1512_1_92 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 20) ec59007_1512_1_92

private theorem ec59007_1512_1_181 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec59007_1512_1_92) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec59007_1512_1_92 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_92 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 20) ec59007_1512_1_92

private theorem ec59007_1512_1_213 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec59007_1512_1_153), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 s ec59007_1512_1_153 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 12) ec59007_1512_1_153

private theorem ec59007_1512_1_224 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec59007_1512_1_153) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 12) ec59007_1512_1_153

private theorem ec59007_1512_1_226 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec59007_1512_1_153) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_1512_1_153 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_1512_1_153 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec59007_1512_1_153 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_1512_1_153 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 12) ec59007_1512_1_153

private theorem ec59007_1512_1_231 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec59007_1512_1_153) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_1512_1_153 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_153 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 12) ec59007_1512_1_153

private theorem ec59007_1512_1_234 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec59007_1512_1_153) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_1512_1_153 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_153 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 12) ec59007_1512_1_153

private theorem ec59007_1512_1_252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec59007_1512_1_16 p i)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec59007_1512_1_16 p i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec59007_1512_1_16 p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_74 (nat_lit 2) (ec59007_1512_1_16 p i)

private theorem ec59007_1512_1_342 :
    ∀ (r : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec59007_1512_1_133 (ec59007_1512_1_76 r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1512_1_133 (ec59007_1512_1_76 r)) :=
  fun (r : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 ec59007_1512_1_133 (ec59007_1512_1_76 r)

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

private theorem ec59007_1512_1_523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1512_1_501 p))) (ec59007_1512_1_501 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_513 p).2

private theorem ec59007_1512_1_524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1512_1_502 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_509 p).1

private theorem ec59007_1512_1_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1512_1_502 p))) (ec59007_1512_1_502 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_509 p).2

private theorem ec59007_1512_1_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1512_1_501 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_513 p).1

private theorem ec59007_1512_1_527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_500 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_500 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_500 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_500 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p))) (@LE.le Real Real.instLE (ec59007_1512_1_500 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec59007_1512_1_500 p)

private theorem ec59007_1512_1_530 :
    ∀ (r c : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec59007_1512_1_451 r) (ec59007_1512_1_89 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_451 r) (ec59007_1512_1_89 c)) :=
  fun (r c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec59007_1512_1_451 r) (ec59007_1512_1_89 c)

private theorem ec59007_1512_1_559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_85 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_475 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_85 p) → @LT.lt Real Real.instLT (ec59007_1512_1_475 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_85 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_475 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_85 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_1512_1_475 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_85 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_475 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_85 p) → @LE.le Real Real.instLE (ec59007_1512_1_475 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1512_1_85 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_475 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1512_1_85 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_1512_1_475 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_85 p) → @LE.le Real Real.instLE (ec59007_1512_1_85 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_475 p) → @LE.le Real Real.instLE (ec59007_1512_1_475 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_85 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_475 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_85 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_475 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_1512_1_85 p) (ec59007_1512_1_475 p)

private theorem ec59007_1512_1_575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_462 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) (ec59007_1512_1_462 p) (ec59007_1512_1_65 p)

private theorem ec59007_1512_1_578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_85 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_475 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_85 p) → @LE.le Real Real.instLE (ec59007_1512_1_475 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1512_1_85 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_475 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1512_1_85 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_1512_1_475 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_85 p) → @LE.le Real Real.instLE (ec59007_1512_1_85 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_475 p) → @LE.le Real Real.instLE (ec59007_1512_1_475 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_85 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_475 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_85 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_475 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_559 p).2.2.2.2

private theorem ec59007_1512_1_585 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec59007_1512_1_468 ec59007_1512_1_75) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec59007_1512_1_75) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec59007_1512_1_75) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec59007_1512_1_468 ec59007_1512_1_75 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec59007_1512_1_593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : Nat), @Eq Real (ec59007_1512_1_581 p r) (ec59007_1512_1_581 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_1512_1_581 p r)

private theorem ec59007_1512_1_648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_602 r c) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LT.lt Real Real.instLT (ec59007_1512_1_602 r c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_602 r c) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_1512_1_602 r c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_602 r c) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LE.le Real Real.instLE (ec59007_1512_1_602 r c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_602 r c) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_1512_1_602 r c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LE.le Real Real.instLE (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_602 r c) → @LE.le Real Real.instLE (ec59007_1512_1_602 r c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_40 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_602 r c)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_40 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_602 r c)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ ec59007_1512_1_101 p (ec59007_1512_1_602 r c)

private theorem ec59007_1512_1_654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_596 p c i) ec59007_1512_1_92 (ec59007_1512_1_596 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_167 (ec59007_1512_1_596 p c i)

private theorem ec59007_1512_1_656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_596 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_596 p c i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_92 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_145 (ec59007_1512_1_596 p c i)

private theorem ec59007_1512_1_657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_92 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_145 (ec59007_1512_1_591 p d i)

private theorem ec59007_1512_1_659 :
    ∀ (r c d : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec59007_1512_1_602 r c) (ec59007_1512_1_95 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_602 r c) (ec59007_1512_1_95 d)) :=
  fun (r c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec59007_1512_1_602 r c) (ec59007_1512_1_95 d)

private theorem ec59007_1512_1_660 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_92 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_181 (ec59007_1512_1_591 p d i)

private theorem ec59007_1512_1_663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_596 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_596 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_92 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_181 (ec59007_1512_1_596 p c i)

private theorem ec59007_1512_1_664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i) ec59007_1512_1_92 (ec59007_1512_1_591 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_167 (ec59007_1512_1_591 p d i)

private theorem ec59007_1512_1_689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1512_1_678 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_678 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec59007_1512_1_678 p)

private theorem ec59007_1512_1_713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat), @Eq Real (ec59007_1512_1_700 p r c) (ec59007_1512_1_700 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_1512_1_700 p r c)

private theorem ec59007_1512_1_774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_503 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_545 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_503 p) → @LT.lt Real Real.instLT (ec59007_1512_1_545 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_503 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_545 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_503 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_1512_1_545 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_503 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_545 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_503 p) → @LE.le Real Real.instLE (ec59007_1512_1_545 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1512_1_503 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_545 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1512_1_503 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_1512_1_545 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_503 p) → @LE.le Real Real.instLE (ec59007_1512_1_503 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_545 p) → @LE.le Real Real.instLE (ec59007_1512_1_545 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_503 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_545 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_503 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_545 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)

private theorem ec59007_1512_1_775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), And (@LE.le Real Real.instLE (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_725 r c d) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_725 r c d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_1512_1_725 r c d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_725 r c d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LE.le Real Real.instLE (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_725 r c d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_725 r c d) → @LE.le Real Real.instLE (ec59007_1512_1_725 r c d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_725 r c d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_725 r c d)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_725 r c d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_40 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_725 r c d)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_725 r c d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_725 r c d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_40 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_725 r c d)))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ (ec59007_1512_1_101 p (ec59007_1512_1_725 r c d)).2.2.2.2.2.2

private theorem ec59007_1512_1_791 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @Eq Real (ec59007_1512_1_790 p r c d) (ec59007_1512_1_790 p r c d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_1512_1_790 p r c d)

private theorem ec59007_1512_1_801 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_515 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_526 p) (ec59007_1512_1_50 p)

private theorem ec59007_1512_1_817 :
    ∀ (r d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_756 r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_756 r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_153 d) :=
  fun (r : Nat) ↦ ec59007_1512_1_231 (ec59007_1512_1_756 r)

private theorem ec59007_1512_1_823 :
    ∀ (r : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_756 r) ec59007_1512_1_153 (ec59007_1512_1_756 r) :=
  fun (r : Nat) ↦ ec59007_1512_1_213 (ec59007_1512_1_756 r)

private theorem ec59007_1512_1_824 :
    ∀ (r d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_756 r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_756 r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_153 d) :=
  fun (r : Nat) ↦ ec59007_1512_1_234 (ec59007_1512_1_756 r)

private theorem ec59007_1512_1_826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), Not (@LE.le Real Real.instLE (ec59007_1512_1_790 p r c d) (ec59007_1512_1_16 p i)) → @LT.lt Real Real.instLT (ec59007_1512_1_16 p i) (ec59007_1512_1_790 p r c d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec59007_1512_1_790 p r c d) (ec59007_1512_1_16 p i)

private theorem ec59007_1512_1_829 :
    ∀ (r d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_756 r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_756 r) d t :=
  fun (r : Nat) ↦ ec59007_1512_1_224 (ec59007_1512_1_756 r)

private theorem ec59007_1512_1_834 :
    ∀ (r k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_820 r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_820 r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_820 r) (Nat.add k l) (Bool.or s t) :=
  fun (r : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_820 r)

private theorem ec59007_1512_1_848 :
    ∀ (r : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_820 r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (r : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1512_1_820 r)

private theorem ec59007_1512_1_863 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_113 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789

private theorem ec59007_1512_1_871 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_113 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789

private theorem ec59007_1512_1_873 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 ec59007_1512_1_113 ec59007_1512_1_789 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789

private theorem ec59007_1512_1_1010 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_934 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_78 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_934 p) (ec59007_1512_1_78 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_934 p) → @LT.lt Real Real.instLT (ec59007_1512_1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_934 p) (ec59007_1512_1_78 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_934 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_78 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_934 p) (ec59007_1512_1_78 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_934 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_1512_1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_934 p) (ec59007_1512_1_78 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_934 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_78 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_934 p) (ec59007_1512_1_78 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_934 p) → @LE.le Real Real.instLE (ec59007_1512_1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_934 p) (ec59007_1512_1_78 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1512_1_934 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_78 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_934 p) (ec59007_1512_1_78 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1512_1_934 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_1512_1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_934 p) (ec59007_1512_1_78 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_934 p) → @LE.le Real Real.instLE (ec59007_1512_1_934 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_934 p) (ec59007_1512_1_78 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_78 p) → @LE.le Real Real.instLE (ec59007_1512_1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_934 p) (ec59007_1512_1_78 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_934 p) (ec59007_1512_1_78 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_934 p) (ec59007_1512_1_78 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_934 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_78 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_934 p) (ec59007_1512_1_78 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_934 p) (ec59007_1512_1_78 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_934 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_78 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_1512_1_934 p) (ec59007_1512_1_78 p)

private theorem ec59007_1512_1_1075 :
    ∀ (r c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_976 r c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_976 r c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_153 d) :=
  fun (r c : Nat) ↦ ec59007_1512_1_231 (ec59007_1512_1_976 r c)

private theorem ec59007_1512_1_1077 :
    ∀ (r c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_976 r c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_976 r c) d t :=
  fun (r c : Nat) ↦ ec59007_1512_1_224 (ec59007_1512_1_976 r c)

private theorem ec59007_1512_1_1079 :
    ∀ (r c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_976 r c) ec59007_1512_1_153 (ec59007_1512_1_976 r c) :=
  fun (r c : Nat) ↦ ec59007_1512_1_213 (ec59007_1512_1_976 r c)

private theorem ec59007_1512_1_1081 :
    ∀ (r c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_976 r c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_976 r c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_153 d) :=
  fun (r c : Nat) ↦ ec59007_1512_1_234 (ec59007_1512_1_976 r c)

private theorem ec59007_1512_1_1094 :
    ∀ (r c k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1078 r c) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1078 r c) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1078 r c) (Nat.add k l) (Bool.or s t) :=
  fun (r c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_1078 r c)

private theorem ec59007_1512_1_1096 :
    ∀ (r c : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1078 r c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (r c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1512_1_1078 r c)

private theorem ec59007_1512_1_1155 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_85 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_1062 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_1512_1_85 p) (ec59007_1512_1_1062 p) (ec59007_1512_1_116 p)

private theorem ec59007_1512_1_1230 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_596 p c i) ec59007_1512_1_0 (ec59007_1512_1_198 p i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_147 (ec59007_1512_1_596 p c i) ec59007_1512_1_0 (ec59007_1512_1_423 p c) (ec59007_1512_1_198 p i) (ec59007_1512_1_654 p c i)

private theorem ec59007_1512_1_1233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i) ec59007_1512_1_0 (ec59007_1512_1_198 p i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_147 (ec59007_1512_1_591 p d i) ec59007_1512_1_0 (ec59007_1512_1_424 p d) (ec59007_1512_1_198 p i) (ec59007_1512_1_664 p d i)

private theorem ec59007_1512_1_1271 :
    ∀ (r c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) :=
  fun (r c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d)

private theorem ec59007_1512_1_1273 :
    ∀ (r c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_184 d_1) :=
  fun (r c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d)

private theorem ec59007_1512_1_1274 :
    ∀ (r c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_1196 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_1196 r c d) d_1 t :=
  fun (r c d : Nat) ↦ ec59007_1512_1_224 (ec59007_1512_1_1196 r c d)

private theorem ec59007_1512_1_1275 :
    ∀ (r c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) d_1 t :=
  fun (r c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d)

private theorem ec59007_1512_1_1276 :
    ∀ (r c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_1196 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_1196 r c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_153 d_1) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_231 (ec59007_1512_1_1196 r c d)

private theorem ec59007_1512_1_1277 :
    ∀ (r c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_1196 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_1196 r c d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_153 d_1) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_234 (ec59007_1512_1_1196 r c d)

private theorem ec59007_1512_1_1278 :
    ∀ (r c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_184 d_1) :=
  fun (r c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d)

private theorem ec59007_1512_1_1280 :
    ∀ (r c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_1196 r c d) ec59007_1512_1_153 (ec59007_1512_1_1196 r c d) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_213 (ec59007_1512_1_1196 r c d)

private theorem ec59007_1512_1_1290 :
    ∀ (r c d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1272 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1272 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (r c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1512_1_1272 r c d)

private theorem ec59007_1512_1_1295 :
    ∀ (r c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1268 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (r c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1512_1_1268 r c d)

private theorem ec59007_1512_1_1298 :
    ∀ (r c d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1268 r c d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1268 r c d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1268 r c d) (Nat.add k l) (Bool.or s t) :=
  fun (r c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_1268 r c d)

private theorem ec59007_1512_1_1369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 4)) (ec59007_1512_1_602 r c))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 4)) (ec59007_1512_1_700 p r c)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ ec59007_1512_1_82 p (ec59007_1512_1_602 r c) (ec59007_1512_1_700 p r c) (ec59007_1512_1_713 p r c)

private theorem ec59007_1512_1_1429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1512_1_114) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_344 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_462 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec59007_1512_1_346 p).1 (ec59007_1512_1_801 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec59007_1512_1_462 p) (ec59007_1512_1_65 p)))

private theorem ec59007_1512_1_1499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_268 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i)

private theorem ec59007_1512_1_1500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) d_1 t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i)

private theorem ec59007_1512_1_1501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i)

private theorem ec59007_1512_1_1503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_268 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i)

private theorem ec59007_1512_1_1504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1502 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1502 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1512_1_1502 p r c d i)

private theorem ec59007_1512_1_1507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1502 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1502 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1502 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_1502 p r c d i)

private theorem ec59007_1512_1_1508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1502 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1502 p r c d i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1502 p r c d i) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_1502 p r c d i)

private theorem ec59007_1512_1_1526 :
    ∀ (r : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_756 r) ec59007_1512_1_93 (ec59007_1512_1_636 r) :=
  fun (r : Nat) ↦ ec59007_1512_1_829 r ec59007_1512_1_93 (ec59007_1512_1_139 r) (ec59007_1512_1_636 r) (ec59007_1512_1_823 r)

private theorem ec59007_1512_1_1535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_459 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_78 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1512_1_459 p) (ec59007_1512_1_78 p) (ec59007_1512_1_69 p) (ec59007_1512_1_1429 p)

private theorem ec59007_1512_1_1565 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 ec59007_1512_1_15 ec59007_1512_1_327 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 ec59007_1512_1_15 ec59007_1512_1_665 ec59007_1512_1_327 ec59007_1512_1_873

private theorem ec59007_1512_1_1628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_303 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i)

private theorem ec59007_1512_1_1631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) d_1 t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i)

private theorem ec59007_1512_1_1632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i)

private theorem ec59007_1512_1_1633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_303 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i)

private theorem ec59007_1512_1_1636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1635 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1635 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1635 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_1635 p r c d i)

private theorem ec59007_1512_1_1638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1635 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1635 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1512_1_1635 p r c d i)

private theorem ec59007_1512_1_1639 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1635 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1635 p r c d i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1635 p r c d i) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_1635 p r c d i)

private theorem ec59007_1512_1_1799 :
    ∀ (r c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_976 r c) ec59007_1512_1_93 (ec59007_1512_1_860 r c) :=
  fun (r c : Nat) ↦ ec59007_1512_1_1077 r c ec59007_1512_1_93 (ec59007_1512_1_137 c) (ec59007_1512_1_860 r c) (ec59007_1512_1_1079 r c)

private theorem ec59007_1512_1_1838 :
    ∀ (r : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_756 r) ec59007_1512_1_9 ec59007_1512_1_306 :=
  fun (r : Nat) ↦ ec59007_1512_1_829 r ec59007_1512_1_9 (ec59007_1512_1_451 r) ec59007_1512_1_306 (ec59007_1512_1_1526 r)

private theorem ec59007_1512_1_1903 :
    ∀ (r c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_1196 r c d) ec59007_1512_1_93 (ec59007_1512_1_755 r c d) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_1274 r c d ec59007_1512_1_93 (ec59007_1512_1_725 r c d) (ec59007_1512_1_755 r c d) (ec59007_1512_1_1280 r c d)

private theorem ec59007_1512_1_1904 :
    ∀ (r c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d)) (ec59007_1512_1_725 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_184 ec59007_1512_1_106) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_1278 r c d ec59007_1512_1_106 (ec59007_1512_1_725 r c d) (ec59007_1512_1_754 r c d) (ec59007_1512_1_1271 r c d)

private theorem ec59007_1512_1_1905 :
    ∀ (r c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) ec59007_1512_1_106 (ec59007_1512_1_754 r c d) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_1275 r c d ec59007_1512_1_106 (ec59007_1512_1_725 r c d) (ec59007_1512_1_754 r c d) (ec59007_1512_1_1271 r c d)

private theorem ec59007_1512_1_1956 :
    ∀ (r c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_976 r c) ec59007_1512_1_9 (ec59007_1512_1_644 r c) :=
  fun (r c : Nat) ↦ ec59007_1512_1_1077 r c ec59007_1512_1_9 (ec59007_1512_1_451 r) (ec59007_1512_1_644 r c) (ec59007_1512_1_1799 r c)

private theorem ec59007_1512_1_1993 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) ec59007_1512_1_169 (ec59007_1512_1_1346 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1500 p r c d i ec59007_1512_1_169 (ec59007_1512_1_424 p d) (ec59007_1512_1_1346 p r c d i) (ec59007_1512_1_1501 p r c d i)

private theorem ec59007_1512_1_2002 :
    ∀ (r c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1512_1_153 (ec59007_1512_1_1196 r c d) ec59007_1512_1_9 (ec59007_1512_1_276 d) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_1274 r c d ec59007_1512_1_9 (ec59007_1512_1_602 r c) (ec59007_1512_1_276 d) (ec59007_1512_1_1903 r c d)

private theorem ec59007_1512_1_2003 :
    ∀ (r c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) ec59007_1512_1_34 (ec59007_1512_1_323 d) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_1275 r c d ec59007_1512_1_34 (ec59007_1512_1_602 r c) (ec59007_1512_1_323 d) (ec59007_1512_1_1905 r c d)

private theorem ec59007_1512_1_2054 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) ec59007_1512_1_243 (ec59007_1512_1_1511 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1631 p r c d i ec59007_1512_1_243 (ec59007_1512_1_423 p c) (ec59007_1512_1_1511 p r c d i) (ec59007_1512_1_1632 p r c d i)

private theorem ec59007_1512_1_2084 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) ec59007_1512_1_110 (ec59007_1512_1_916 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1500 p r c d i ec59007_1512_1_110 (ec59007_1512_1_700 p r c) (ec59007_1512_1_916 p r c d i) (ec59007_1512_1_1993 p r c d i)

private theorem ec59007_1512_1_2122 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) ec59007_1512_1_151 (ec59007_1512_1_1347 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1631 p r c d i ec59007_1512_1_151 (ec59007_1512_1_581 p r) (ec59007_1512_1_1347 p r c d i) (ec59007_1512_1_2054 p r c d i)

private theorem ec59007_1512_1_2126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) ec59007_1512_1_29 (ec59007_1512_1_835 p r c d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1500 p r c d i ec59007_1512_1_29 (ec59007_1512_1_16 p i) (ec59007_1512_1_835 p r c d) (ec59007_1512_1_2084 p r c d i)

private theorem ec59007_1512_1_2155 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i)) (ec59007_1512_1_790 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_268 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1503 p r c d i (nat_lit 1) (ec59007_1512_1_790 p r c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec59007_1512_1_2126 p r c d i)

private theorem ec59007_1512_1_2169 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) ec59007_1512_1_84 (ec59007_1512_1_927 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1631 p r c d i ec59007_1512_1_84 (ec59007_1512_1_700 p r c) (ec59007_1512_1_927 p r c d i) (ec59007_1512_1_2122 p r c d i)

private theorem ec59007_1512_1_2196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) ec59007_1512_1_6 (ec59007_1512_1_833 p r c d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1631 p r c d i ec59007_1512_1_6 (ec59007_1512_1_16 p i) (ec59007_1512_1_833 p r c d) (ec59007_1512_1_2169 p r c d i)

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

private theorem ec59007_1512_1_2205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_2201 p d i)

private theorem ec59007_1512_1_2221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1512_1_934 p) (ec59007_1512_1_805 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec59007_1512_1_503 p) (ec59007_1512_1_678 p) (ec59007_1512_1_545 p) (ec59007_1512_1_934 p) (ec59007_1512_1_805 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_q842 (ec59007_1512_1_587 p (ec59007_1512_1_678 p)) (ec59007_1512_1_934 p) (ec59007_1512_1_1080 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec59007_1512_1_503 p) (ec59007_1512_1_678 p) (ec59007_1512_1_649 p) (ec59007_1512_1_778 p) (ec59007_1512_1_1080 p) (ec59007_1512_1_514 p) (ec59007_1512_1_689 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec59007_1512_1_503 p) ec59007_1512_1_133 (ec59007_1512_1_778 p) (ec59007_1512_1_778 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec59007_1512_1_778 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec59007_1512_1_678 p) (ec59007_1512_1_503 p) (ec59007_1512_1_778 p) (ec59007_1512_1_649 p) (ec59007_1512_1_1080 p) (ec59007_1512_1_689 p) (ec59007_1512_1_514 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec59007_1512_1_503 p) (ec59007_1512_1_778 p) ec59007_1512_1_133 (ec59007_1512_1_778 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_q842 (ec59007_1512_1_778 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_1512_1_805 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec59007_1512_1_678 p) (ec59007_1512_1_545 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec59007_1512_1_133 (ec59007_1512_1_545 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842))

private theorem ec59007_1512_1_2228 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_665 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 (Nat.add ec59007_1512_1_338 ec59007_1512_1_474) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_665 (nat_lit 0) (ec59007_1512_1_118 ec59007_1512_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_1512_1_864) (ec59007_1512_1_871 ec59007_1512_1_15 ec59007_1512_1_665 ec59007_1512_1_327 ec59007_1512_1_873) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_1512_1_864 ec59007_1512_1_338 ec59007_1512_1_474 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_1512_1_864 ec59007_1512_1_235 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_1512_1_864 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_133 (nat_lit 0) ec59007_1512_1_175 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_1512_1_864) (ec59007_1512_1_863 (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_1512_1_1565) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_1512_1_864 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec59007_1512_1_133) ec59007_1512_1_665 ec59007_1512_1_251 ec59007_1512_1_216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_1512_1_864 ec59007_1512_1_133 ec59007_1512_1_158 (nat_lit 10000000000) (ec59007_1512_1_871 (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_1512_1_1565)) (ec59007_1512_1_863 ec59007_1512_1_15 ec59007_1512_1_665 ec59007_1512_1_327 ec59007_1512_1_873) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec59007_1512_1_665 ec59007_1512_1_133 Bool.false (nat_lit 10000000000) (nat_lit 0) ec59007_1512_1_585)))

private theorem ec59007_1512_1_2230 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)

private theorem ec59007_1512_1_2231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_849 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)

private theorem ec59007_1512_1_2232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_849 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)

private theorem ec59007_1512_1_2234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 220254291792556280439161536971628871680) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 220254291792556280439161536971628871680) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 220254291792556280439161536971628871680) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) d_1 t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)

private theorem ec59007_1512_1_2235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_1512_1_2233 p r c d i)

private theorem ec59007_1512_1_2236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_2233 p r c d i)

private theorem ec59007_1512_1_2237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1512_1_2233 p r c d i)

private theorem ec59007_1512_1_2238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_2233 p r c d i)

private theorem ec59007_1512_1_2239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_2233 p r c d i)

private theorem ec59007_1512_1_2240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1512_1_2233 p r c d i)

private theorem ec59007_1512_1_2241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_1512_1_2233 p r c d i)

private theorem ec59007_1512_1_2243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1512_1_2233 p r c d i)

private theorem ec59007_1512_1_2244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_2233 p r c d i)

private theorem ec59007_1512_1_2248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_103 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_665 (ec59007_1512_1_103 p) ec59007_1512_1_2228 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec59007_1512_1_2255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)

private theorem ec59007_1512_1_2256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)

private theorem ec59007_1512_1_2257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)

private theorem ec59007_1512_1_2259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)

private theorem ec59007_1512_1_2260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) ec59007_1512_1_133 ec59007_1512_1_908 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_1512_1_133) (Nat.mul n ec59007_1512_1_908) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2267 p c i ec59007_1512_1_133 ec59007_1512_1_908

private theorem ec59007_1512_1_2280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_503 p) (ec59007_1512_1_545 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_774 p).1 ((ec59007_1512_1_420 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_521 p) (ec59007_1512_1_91 p) (ec59007_1512_1_524 p) (ec59007_1512_1_21 p))) ((ec59007_1512_1_527 p).2.1 ((ec59007_1512_1_419 p).1 (ec59007_1512_1_2248 p)))

private theorem ec59007_1512_1_2295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) d_1 t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)

private theorem ec59007_1512_1_2296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)

private theorem ec59007_1512_1_2297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_938 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)

private theorem ec59007_1512_1_2298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1170992241963728331716312917856523388480) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1170992241963728331716312917856523388480) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1170992241963728331716312917856523388480) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_938 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)

private theorem ec59007_1512_1_2299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_2294 p r c d i)

private theorem ec59007_1512_1_2300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_2294 p r c d i)

private theorem ec59007_1512_1_2301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_1512_1_2294 p r c d i)

private theorem ec59007_1512_1_2302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1512_1_2294 p r c d i)

private theorem ec59007_1512_1_2303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_2294 p r c d i)

private theorem ec59007_1512_1_2304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1512_1_2294 p r c d i)

private theorem ec59007_1512_1_2305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1512_1_2294 p r c d i)

private theorem ec59007_1512_1_2306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_1512_1_2294 p r c d i)

private theorem ec59007_1512_1_2307 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_2294 p r c d i)

private theorem ec59007_1512_1_2308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1512_1_2294 p r c d i)

private theorem ec59007_1512_1_2310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)

private theorem ec59007_1512_1_2312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) d_1 t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)

private theorem ec59007_1512_1_2313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)

private theorem ec59007_1512_1_2314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_942 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)

private theorem ec59007_1512_1_2316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_2311 p r c d i)

private theorem ec59007_1512_1_2318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1512_1_2311 p r c d i)

private theorem ec59007_1512_1_2319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_2311 p r c d i)

private theorem ec59007_1512_1_2320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_1512_1_2311 p r c d i)

private theorem ec59007_1512_1_2321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_2311 p r c d i)

private theorem ec59007_1512_1_2322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1512_1_2311 p r c d i)

private theorem ec59007_1512_1_2323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_2311 p r c d i)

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

private theorem ec59007_1512_1_2335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_2327 p r c d i)

private theorem ec59007_1512_1_2336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1512_1_2327 p r c d i)

private theorem ec59007_1512_1_2338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_1512_1_2327 p r c d i)

private theorem ec59007_1512_1_2339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_2327 p r c d i)

private theorem ec59007_1512_1_2355 :
    ∀ (r : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_451 r) :=
  fun (r : Nat) ↦ ec59007_1512_1_226 (ec59007_1512_1_756 r) (ec59007_1512_1_336 ec59007_1512_1_780) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_451 r) (nat_lit 0) ec59007_1512_1_291 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_1512_1_820 r)) (ec59007_1512_1_817 r ec59007_1512_1_9 (ec59007_1512_1_451 r) ec59007_1512_1_306 (ec59007_1512_1_1526 r)) (nat_lit 0) ((by decide +kernel)) (ec59007_1512_1_834 r ec59007_1512_1_277 ec59007_1512_1_780 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_820 r) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_133 (nat_lit 0) ec59007_1512_1_218 (ec59007_1512_1_848 r) (ec59007_1512_1_824 r (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec59007_1512_1_1838 r)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842) (ec59007_1512_1_834 r ec59007_1512_1_400 ec59007_1512_1_646 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_820 r) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_139 r) (nat_lit 0) ec59007_1512_1_350 (ec59007_1512_1_848 r) (ec59007_1512_1_824 r ec59007_1512_1_93 (ec59007_1512_1_139 r) (ec59007_1512_1_636 r) (ec59007_1512_1_823 r)) (Real.log_natCast_nonneg r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1512_1_820 r) (ec59007_1512_1_355 r) (ec59007_1512_1_451 r) ec59007_1512_1_506 ec59007_1512_1_322 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_1512_1_820 r) ec59007_1512_1_133 (ec59007_1512_1_139 r) ec59007_1512_1_227 ec59007_1512_1_348 (ec59007_1512_1_817 r (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec59007_1512_1_1838 r)) (ec59007_1512_1_817 r ec59007_1512_1_93 (ec59007_1512_1_139 r) (ec59007_1512_1_636 r) (ec59007_1512_1_823 r))) (ec59007_1512_1_824 r ec59007_1512_1_9 (ec59007_1512_1_451 r) ec59007_1512_1_306 (ec59007_1512_1_1526 r)) (ec59007_1512_1_342 r))))

private theorem ec59007_1512_1_2365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_934 p) (ec59007_1512_1_78 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_1010 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_805 p) (ec59007_1512_1_934 p) (ec59007_1512_1_2280 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_1512_1_934 p) (ec59007_1512_1_805 p) (ec59007_1512_1_2221 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_459 p) (ec59007_1512_1_78 p) (ec59007_1512_1_1429 p) (ec59007_1512_1_69 p))

private theorem ec59007_1512_1_2366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_934 p) (ec59007_1512_1_78 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_934 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_78 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_1010 p).2.2.2.2.2.2.2.2.2.2.1 (ec59007_1512_1_2365 p)

private theorem ec59007_1512_1_2367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_85 p) (ec59007_1512_1_475 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_559 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_1062 p) (ec59007_1512_1_85 p) (ec59007_1512_1_2365 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_1512_1_85 p) (ec59007_1512_1_1062 p) (ec59007_1512_1_116 p))) ((ec59007_1512_1_345 p).1 (ec59007_1512_1_801 p))

private theorem ec59007_1512_1_2372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_797 (ec59007_1512_1_2186 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_797 (ec59007_1512_1_163 p) (ec59007_1512_1_2186 p d i) (ec59007_1512_1_2199 p d i)

private theorem ec59007_1512_1_2376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_811 (ec59007_1512_1_2217 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_811 (ec59007_1512_1_163 p) (ec59007_1512_1_2217 p r c d i) (ec59007_1512_1_2230 p r c d i)

private theorem ec59007_1512_1_2378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_866 (ec59007_1512_1_2224 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_866 (ec59007_1512_1_163 p) (ec59007_1512_1_2224 p c i) (ec59007_1512_1_2256 p c i)

private theorem ec59007_1512_1_2380 :
    ∀ (r c : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_602 r c) :=
  fun (r c : Nat) ↦ ec59007_1512_1_226 (ec59007_1512_1_976 r c) (ec59007_1512_1_396 ec59007_1512_1_781) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_602 r c) (nat_lit 0) ec59007_1512_1_227 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_1512_1_1078 r c)) (ec59007_1512_1_1075 r c (nat_lit 1) (ec59007_1512_1_602 r c) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec59007_1512_1_1956 r c)) (nat_lit 0) ((by decide +kernel)) (ec59007_1512_1_1094 r c ec59007_1512_1_365 ec59007_1512_1_781 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_1078 r c) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_451 r) (nat_lit 0) ec59007_1512_1_322 (ec59007_1512_1_1096 r c) (ec59007_1512_1_1081 r c ec59007_1512_1_9 (ec59007_1512_1_451 r) (ec59007_1512_1_644 r c) (ec59007_1512_1_1799 r c)) (ec59007_1512_1_2355 r)) (ec59007_1512_1_1094 r c ec59007_1512_1_400 ec59007_1512_1_637 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_1078 r c) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_137 c) (nat_lit 0) ec59007_1512_1_350 (ec59007_1512_1_1096 r c) (ec59007_1512_1_1081 r c ec59007_1512_1_93 (ec59007_1512_1_137 c) (ec59007_1512_1_860 r c) (ec59007_1512_1_1079 r c)) (Real.log_natCast_nonneg c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1512_1_1078 r c) (ec59007_1512_1_550 r c) (ec59007_1512_1_602 r c) ec59007_1512_1_548 ec59007_1512_1_218 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_1512_1_1078 r c) (ec59007_1512_1_451 r) (ec59007_1512_1_137 c) ec59007_1512_1_291 ec59007_1512_1_348 (ec59007_1512_1_1075 r c ec59007_1512_1_9 (ec59007_1512_1_451 r) (ec59007_1512_1_644 r c) (ec59007_1512_1_1799 r c)) (ec59007_1512_1_1075 r c ec59007_1512_1_93 (ec59007_1512_1_137 c) (ec59007_1512_1_860 r c) (ec59007_1512_1_1079 r c))) (ec59007_1512_1_1081 r c (nat_lit 1) (ec59007_1512_1_602 r c) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec59007_1512_1_1956 r c)) (ec59007_1512_1_530 r c))))

private theorem ec59007_1512_1_2382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_923 (ec59007_1512_1_2285 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_923 (ec59007_1512_1_163 p) (ec59007_1512_1_2285 p r c d i) (ec59007_1512_1_2296 p r c d i)

private theorem ec59007_1512_1_2383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_929 (ec59007_1512_1_2287 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_929 (ec59007_1512_1_163 p) (ec59007_1512_1_2287 p r c d i) (ec59007_1512_1_2310 p r c d i)

private theorem ec59007_1512_1_2385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_922 (ec59007_1512_1_2288 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_922 (ec59007_1512_1_163 p) (ec59007_1512_1_2288 p r c d i) (ec59007_1512_1_2328 p r c d i)

private theorem ec59007_1512_1_2387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_776 (ec59007_1512_1_2175 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_776 (ec59007_1512_1_531 p) (ec59007_1512_1_2175 p d i) (ec59007_1512_1_2372 p d i)

private theorem ec59007_1512_1_2388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_797 (ec59007_1512_1_2190 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_797 (ec59007_1512_1_531 p) (ec59007_1512_1_2190 p r c d i) (ec59007_1512_1_2376 p r c d i)

private theorem ec59007_1512_1_2389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_841 (ec59007_1512_1_2216 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_841 (ec59007_1512_1_531 p) (ec59007_1512_1_2216 p c i) (ec59007_1512_1_2378 p c i)

private theorem ec59007_1512_1_2390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_767 (ec59007_1512_1_2171 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_767 (ec59007_1512_1_155 p) (ec59007_1512_1_2171 p d i) (ec59007_1512_1_2387 p d i)

private theorem ec59007_1512_1_2391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_904 (ec59007_1512_1_2276 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_904 (ec59007_1512_1_531 p) (ec59007_1512_1_2276 p r c d i) (ec59007_1512_1_2382 p r c d i)

private theorem ec59007_1512_1_2392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_911 (ec59007_1512_1_2279 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_911 (ec59007_1512_1_531 p) (ec59007_1512_1_2279 p r c d i) (ec59007_1512_1_2383 p r c d i)

private theorem ec59007_1512_1_2393 :
    ∀ (r c d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_725 r c d) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_226 (ec59007_1512_1_1196 r c d) (ec59007_1512_1_396 ec59007_1512_1_757) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_725 r c d) (nat_lit 0) ec59007_1512_1_348 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_1512_1_1268 r c d)) (ec59007_1512_1_1276 r c d ec59007_1512_1_93 (ec59007_1512_1_725 r c d) (ec59007_1512_1_755 r c d) (ec59007_1512_1_1280 r c d)) (nat_lit 0) ((by decide +kernel)) (ec59007_1512_1_1298 r c d ec59007_1512_1_365 ec59007_1512_1_757 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_1268 r c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_602 r c) (nat_lit 0) ec59007_1512_1_322 (ec59007_1512_1_1295 r c d) (ec59007_1512_1_1277 r c d ec59007_1512_1_9 (ec59007_1512_1_602 r c) (ec59007_1512_1_276 d) (ec59007_1512_1_1903 r c d)) (ec59007_1512_1_2380 r c)) (ec59007_1512_1_1298 r c d ec59007_1512_1_277 ec59007_1512_1_652 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_1268 r c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_144 d) (nat_lit 0) ec59007_1512_1_218 (ec59007_1512_1_1295 r c d) (ec59007_1512_1_1277 r c d (nat_lit 1) (ec59007_1512_1_144 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec59007_1512_1_2002 r c d)) (Real.log_natCast_nonneg d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1512_1_1268 r c d) (ec59007_1512_1_671 r c d) (ec59007_1512_1_725 r c d) ec59007_1512_1_499 ec59007_1512_1_350 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_1512_1_1268 r c d) (ec59007_1512_1_602 r c) (ec59007_1512_1_144 d) ec59007_1512_1_291 ec59007_1512_1_227 (ec59007_1512_1_1276 r c d ec59007_1512_1_9 (ec59007_1512_1_602 r c) (ec59007_1512_1_276 d) (ec59007_1512_1_1903 r c d)) (ec59007_1512_1_1276 r c d (nat_lit 1) (ec59007_1512_1_144 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec59007_1512_1_2002 r c d))) (ec59007_1512_1_1277 r c d ec59007_1512_1_93 (ec59007_1512_1_725 r c d) (ec59007_1512_1_755 r c d) (ec59007_1512_1_1280 r c d)) (ec59007_1512_1_659 r c d))))

private theorem ec59007_1512_1_2396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_895 (ec59007_1512_1_2283 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_895 (ec59007_1512_1_531 p) (ec59007_1512_1_2283 p r c d i) (ec59007_1512_1_2385 p r c d i)

private theorem ec59007_1512_1_2399 :
    ∀ (r c d : Nat), @LT.lt Real Real.instLT (ec59007_1512_1_617 d) (ec59007_1512_1_738 r c d) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1512_1_725 r c d) (ec59007_1512_1_205 d) → False :=
  fun (r c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1512_1_725 r c d) (ec59007_1512_1_205 d)) (ec59007_1512_1_738 r c d) (ec59007_1512_1_617 d) (ec59007_1512_1_119 (ec59007_1512_1_725 r c d) (ec59007_1512_1_144 d) (ec59007_1512_1_2393 r c d))

private theorem ec59007_1512_1_2400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1512_1_40 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1512_1_790 p r c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1512_1_40 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_725 r c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1512_1_790 p r c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec59007_1512_1_775 p r c d).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_725 r c d) (ec59007_1512_1_2393 r c d))

private theorem ec59007_1512_1_2401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_790 p r c d) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1512_1_40 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1512_1_40 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec59007_1512_1_790 p r c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_2400 p r c d)

private theorem ec59007_1512_1_2411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_776 (ec59007_1512_1_2185 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_776 (ec59007_1512_1_155 p) (ec59007_1512_1_2185 p r c d i) (ec59007_1512_1_2388 p r c d i)

private theorem ec59007_1512_1_2415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_807 (ec59007_1512_1_2194 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_807 (ec59007_1512_1_155 p) (ec59007_1512_1_2194 p c i) (ec59007_1512_1_2389 p c i)

private theorem ec59007_1512_1_2425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_761 (ec59007_1512_1_2161 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_761 (ec59007_1512_1_529 p) (ec59007_1512_1_2161 p d i) (ec59007_1512_1_2390 p d i)

private theorem ec59007_1512_1_2436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_890 (ec59007_1512_1_2270 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_890 (ec59007_1512_1_155 p) (ec59007_1512_1_2270 p r c d i) (ec59007_1512_1_2391 p r c d i)

private theorem ec59007_1512_1_2437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_882 (ec59007_1512_1_2271 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_882 (ec59007_1512_1_155 p) (ec59007_1512_1_2271 p r c d i) (ec59007_1512_1_2392 p r c d i)

private theorem ec59007_1512_1_2442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_767 (ec59007_1512_1_2174 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_767 (ec59007_1512_1_529 p) (ec59007_1512_1_2174 p r c d i) (ec59007_1512_1_2411 p r c d i)

private theorem ec59007_1512_1_2445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_887 (ec59007_1512_1_2273 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_887 (ec59007_1512_1_155 p) (ec59007_1512_1_2273 p r c d i) (ec59007_1512_1_2396 p r c d i)

private theorem ec59007_1512_1_2452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_795 (ec59007_1512_1_2184 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_795 (ec59007_1512_1_529 p) (ec59007_1512_1_2184 p c i) (ec59007_1512_1_2415 p c i)

private theorem ec59007_1512_1_2457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_83 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 ec59007_1512_1_753) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2203 p d i ec59007_1512_1_753 (ec59007_1512_1_83 p) (ec59007_1512_1_2149 p d i) (ec59007_1512_1_2425 p d i)

private theorem ec59007_1512_1_2458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_753 (ec59007_1512_1_2149 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_753 (ec59007_1512_1_83 p) (ec59007_1512_1_2149 p d i) (ec59007_1512_1_2425 p d i)

private theorem ec59007_1512_1_2459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (ec59007_1512_1_83 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 ec59007_1512_1_753) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i ec59007_1512_1_753 (ec59007_1512_1_83 p) (ec59007_1512_1_2149 p d i) (ec59007_1512_1_2425 p d i)

private theorem ec59007_1512_1_2475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (ec59007_1512_1_738 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_849 ec59007_1512_1_761) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2232 p r c d i ec59007_1512_1_761 (ec59007_1512_1_738 r c d) (ec59007_1512_1_2164 p r c d i) (ec59007_1512_1_2442 p r c d i)

private theorem ec59007_1512_1_2476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_761 (ec59007_1512_1_2164 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_761 (ec59007_1512_1_738 r c d) (ec59007_1512_1_2164 p r c d i) (ec59007_1512_1_2442 p r c d i)

private theorem ec59007_1512_1_2477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_738 r c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_849 ec59007_1512_1_761) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2231 p r c d i ec59007_1512_1_761 (ec59007_1512_1_738 r c d) (ec59007_1512_1_2164 p r c d i) (ec59007_1512_1_2442 p r c d i)

private theorem ec59007_1512_1_2478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (ec59007_1512_1_185 d) ec59007_1512_1_963 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_83 p) (ec59007_1512_1_185 d)) (Nat.add ec59007_1512_1_1243 ec59007_1512_1_963) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2205 p d i (ec59007_1512_1_83 p) (ec59007_1512_1_185 d) ec59007_1512_1_1243 ec59007_1512_1_963 (ec59007_1512_1_2459 p d i)

private theorem ec59007_1512_1_2479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (ec59007_1512_1_484 p) ec59007_1512_1_1179 → @LE.le Real Real.instLE (ec59007_1512_1_83 p) (ec59007_1512_1_484 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1238 ec59007_1512_1_1179) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2213 p d i (ec59007_1512_1_83 p) (ec59007_1512_1_484 p) ec59007_1512_1_1238 ec59007_1512_1_1179 (ec59007_1512_1_2457 p d i)

private theorem ec59007_1512_1_2485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_872 (ec59007_1512_1_2247 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_872 (ec59007_1512_1_529 p) (ec59007_1512_1_2247 p r c d i) (ec59007_1512_1_2436 p r c d i)

private theorem ec59007_1512_1_2488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_876 (ec59007_1512_1_2249 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_876 (ec59007_1512_1_529 p) (ec59007_1512_1_2249 p r c d i) (ec59007_1512_1_2437 p r c d i)

private theorem ec59007_1512_1_2489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_83 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_782) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_782 (ec59007_1512_1_83 p) (ec59007_1512_1_2177 p c i) (ec59007_1512_1_2452 p c i)

private theorem ec59007_1512_1_2490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_83 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_782) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_782 (ec59007_1512_1_83 p) (ec59007_1512_1_2177 p c i) (ec59007_1512_1_2452 p c i)

private theorem ec59007_1512_1_2491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_782 (ec59007_1512_1_2177 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_782 (ec59007_1512_1_83 p) (ec59007_1512_1_2177 p c i) (ec59007_1512_1_2452 p c i)

private theorem ec59007_1512_1_2493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_733 (ec59007_1512_1_2140 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_733 (ec59007_1512_1_490 p) (ec59007_1512_1_2140 p d i) (ec59007_1512_1_2458 p d i)

private theorem ec59007_1512_1_2497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_874 (ec59007_1512_1_2253 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_874 (ec59007_1512_1_529 p) (ec59007_1512_1_2253 p r c d i) (ec59007_1512_1_2445 p r c d i)

private theorem ec59007_1512_1_2506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (ec59007_1512_1_83 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_849 ec59007_1512_1_753) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2232 p r c d i ec59007_1512_1_753 (ec59007_1512_1_83 p) (ec59007_1512_1_2157 p r c d i) (ec59007_1512_1_2476 p r c d i)

private theorem ec59007_1512_1_2507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_83 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_849 ec59007_1512_1_753) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2231 p r c d i ec59007_1512_1_753 (ec59007_1512_1_83 p) (ec59007_1512_1_2157 p r c d i) (ec59007_1512_1_2476 p r c d i)

private theorem ec59007_1512_1_2508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_753 (ec59007_1512_1_2157 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_753 (ec59007_1512_1_83 p) (ec59007_1512_1_2157 p r c d i) (ec59007_1512_1_2476 p r c d i)

private theorem ec59007_1512_1_2509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_196 c) ec59007_1512_1_1059 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_83 p) (ec59007_1512_1_196 c)) (Nat.add ec59007_1512_1_1357 ec59007_1512_1_1059) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2260 p c i (ec59007_1512_1_83 p) (ec59007_1512_1_196 c) ec59007_1512_1_1357 ec59007_1512_1_1059 (ec59007_1512_1_2489 p c i)

private theorem ec59007_1512_1_2510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_484 p) ec59007_1512_1_1248 → @LE.le Real Real.instLE (ec59007_1512_1_83 p) (ec59007_1512_1_484 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1354 ec59007_1512_1_1248) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2268 p c i (ec59007_1512_1_83 p) (ec59007_1512_1_484 p) ec59007_1512_1_1354 ec59007_1512_1_1248 (ec59007_1512_1_2490 p c i)

private theorem ec59007_1512_1_2518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_703 (ec59007_1512_1_2135 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_703 (ec59007_1512_1_161 p) (ec59007_1512_1_2135 p d i) (ec59007_1512_1_2493 p d i)

private theorem ec59007_1512_1_2526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_768 (ec59007_1512_1_2170 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_768 (ec59007_1512_1_497 p) (ec59007_1512_1_2170 p c i) (ec59007_1512_1_2491 p c i)

private theorem ec59007_1512_1_2530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (ec59007_1512_1_83 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_938 ec59007_1512_1_843) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2298 p r c d i ec59007_1512_1_843 (ec59007_1512_1_83 p) (ec59007_1512_1_2225 p r c d i) (ec59007_1512_1_2485 p r c d i)

private theorem ec59007_1512_1_2531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_83 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_938 ec59007_1512_1_843) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2297 p r c d i ec59007_1512_1_843 (ec59007_1512_1_83 p) (ec59007_1512_1_2225 p r c d i) (ec59007_1512_1_2485 p r c d i)

private theorem ec59007_1512_1_2532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_843 (ec59007_1512_1_2225 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_843 (ec59007_1512_1_83 p) (ec59007_1512_1_2225 p r c d i) (ec59007_1512_1_2485 p r c d i)

private theorem ec59007_1512_1_2533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_83 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_942 ec59007_1512_1_847) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2314 p r c d i ec59007_1512_1_847 (ec59007_1512_1_83 p) (ec59007_1512_1_2226 p r c d i) (ec59007_1512_1_2488 p r c d i)

private theorem ec59007_1512_1_2534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (ec59007_1512_1_83 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 ec59007_1512_1_847) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i ec59007_1512_1_847 (ec59007_1512_1_83 p) (ec59007_1512_1_2226 p r c d i) (ec59007_1512_1_2488 p r c d i)

private theorem ec59007_1512_1_2535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_847 (ec59007_1512_1_2226 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_847 (ec59007_1512_1_83 p) (ec59007_1512_1_2226 p r c d i) (ec59007_1512_1_2488 p r c d i)

private theorem ec59007_1512_1_2536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (ec59007_1512_1_484 p) ec59007_1512_1_1172 → @LE.le Real Real.instLE (ec59007_1512_1_83 p) (ec59007_1512_1_484 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1257 ec59007_1512_1_1172) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2239 p r c d i (ec59007_1512_1_83 p) (ec59007_1512_1_484 p) ec59007_1512_1_1257 ec59007_1512_1_1172 (ec59007_1512_1_2507 p r c d i)

private theorem ec59007_1512_1_2537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (ec59007_1512_1_738 r c d) ec59007_1512_1_1291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_83 p) (ec59007_1512_1_738 r c d)) (Nat.add ec59007_1512_1_1264 ec59007_1512_1_1291) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2241 p r c d i (ec59007_1512_1_83 p) (ec59007_1512_1_738 r c d) ec59007_1512_1_1264 ec59007_1512_1_1291 (ec59007_1512_1_2506 p r c d i)

private theorem ec59007_1512_1_2538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_83 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_936 ec59007_1512_1_852) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2329 p r c d i ec59007_1512_1_852 (ec59007_1512_1_83 p) (ec59007_1512_1_2245 p r c d i) (ec59007_1512_1_2497 p r c d i)

private theorem ec59007_1512_1_2539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_83 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_852) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_852 (ec59007_1512_1_83 p) (ec59007_1512_1_2245 p r c d i) (ec59007_1512_1_2497 p r c d i)

private theorem ec59007_1512_1_2540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_852 (ec59007_1512_1_2245 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_852 (ec59007_1512_1_83 p) (ec59007_1512_1_2245 p r c d i) (ec59007_1512_1_2497 p r c d i)

private theorem ec59007_1512_1_2545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_802 p r c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_849 ec59007_1512_1_733) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2231 p r c d i ec59007_1512_1_733 (ec59007_1512_1_802 p r c d) (ec59007_1512_1_2142 p d i) (ec59007_1512_1_2508 p r c d i)

private theorem ec59007_1512_1_2546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (ec59007_1512_1_802 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_849 ec59007_1512_1_733) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2232 p r c d i ec59007_1512_1_733 (ec59007_1512_1_802 p r c d) (ec59007_1512_1_2142 p d i) (ec59007_1512_1_2508 p r c d i)

private theorem ec59007_1512_1_2547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_733 (ec59007_1512_1_2142 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_733 (ec59007_1512_1_802 p r c d) (ec59007_1512_1_2142 p d i) (ec59007_1512_1_2508 p r c d i)

private theorem ec59007_1512_1_2551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_686 (ec59007_1512_1_2121 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_686 (ec59007_1512_1_627 p) (ec59007_1512_1_2121 p d i) (ec59007_1512_1_2518 p d i)

private theorem ec59007_1512_1_2552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_627 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 ec59007_1512_1_686) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2203 p d i ec59007_1512_1_686 (ec59007_1512_1_627 p) (ec59007_1512_1_2121 p d i) (ec59007_1512_1_2518 p d i)

private theorem ec59007_1512_1_2559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (ec59007_1512_1_620 r c) ec59007_1512_1_1110 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_83 p) (ec59007_1512_1_620 r c)) (Nat.add ec59007_1512_1_1417 ec59007_1512_1_1110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2306 p r c d i (ec59007_1512_1_83 p) (ec59007_1512_1_620 r c) ec59007_1512_1_1417 ec59007_1512_1_1110 (ec59007_1512_1_2530 p r c d i)

private theorem ec59007_1512_1_2560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (ec59007_1512_1_484 p) ec59007_1512_1_1368 → @LE.le Real Real.instLE (ec59007_1512_1_83 p) (ec59007_1512_1_484 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add ec59007_1512_1_1418 ec59007_1512_1_1368) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2300 p r c d i (ec59007_1512_1_83 p) (ec59007_1512_1_484 p) ec59007_1512_1_1418 ec59007_1512_1_1368 (ec59007_1512_1_2531 p r c d i)

private theorem ec59007_1512_1_2561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_620 r c) ec59007_1512_1_1082 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_83 p) (ec59007_1512_1_620 r c)) (Nat.add ec59007_1512_1_1413 ec59007_1512_1_1082) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2320 p r c d i (ec59007_1512_1_83 p) (ec59007_1512_1_620 r c) ec59007_1512_1_1413 ec59007_1512_1_1082 (ec59007_1512_1_2534 p r c d i)

private theorem ec59007_1512_1_2564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_759 (ec59007_1512_1_2160 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_759 (ec59007_1512_1_490 p) (ec59007_1512_1_2160 p c i) (ec59007_1512_1_2526 p c i)

private theorem ec59007_1512_1_2565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_484 p) ec59007_1512_1_1350 → @LE.le Real Real.instLE (ec59007_1512_1_83 p) (ec59007_1512_1_484 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1416 ec59007_1512_1_1350) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2319 p r c d i (ec59007_1512_1_83 p) (ec59007_1512_1_484 p) ec59007_1512_1_1416 ec59007_1512_1_1350 (ec59007_1512_1_2533 p r c d i)

private theorem ec59007_1512_1_2566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_620 r c) ec59007_1512_1_1117 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_83 p) (ec59007_1512_1_620 r c)) (Nat.add ec59007_1512_1_1414 ec59007_1512_1_1117) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2338 p r c d i (ec59007_1512_1_83 p) (ec59007_1512_1_620 r c) ec59007_1512_1_1414 ec59007_1512_1_1117 (ec59007_1512_1_2539 p r c d i)

private theorem ec59007_1512_1_2567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_484 p) ec59007_1512_1_1358 → @LE.le Real Real.instLE (ec59007_1512_1_83 p) (ec59007_1512_1_484 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1415 ec59007_1512_1_1358) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2335 p r c d i (ec59007_1512_1_83 p) (ec59007_1512_1_484 p) ec59007_1512_1_1415 ec59007_1512_1_1358 (ec59007_1512_1_2538 p r c d i)

private theorem ec59007_1512_1_2568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (ec59007_1512_1_126 p (ec59007_1512_1_738 r c d)) ec59007_1512_1_1717 → @Eq Real (ec59007_1512_1_802 p r c d) (ec59007_1512_1_126 p (ec59007_1512_1_738 r c d)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1237 ec59007_1512_1_1717) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2240 p r c d i (ec59007_1512_1_802 p r c d) (ec59007_1512_1_126 p (ec59007_1512_1_738 r c d)) ec59007_1512_1_1237 ec59007_1512_1_1717 (ec59007_1512_1_2545 p r c d i)

private theorem ec59007_1512_1_2569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (ec59007_1512_1_99 p i) ec59007_1512_1_1063 → @LE.le Real Real.instLE (ec59007_1512_1_627 p) (ec59007_1512_1_99 p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1186 ec59007_1512_1_1063) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2213 p d i (ec59007_1512_1_627 p) (ec59007_1512_1_99 p i) ec59007_1512_1_1186 ec59007_1512_1_1063 (ec59007_1512_1_2552 p d i)

private theorem ec59007_1512_1_2571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_815 (ec59007_1512_1_2197 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_815 (ec59007_1512_1_802 p r c d) (ec59007_1512_1_2197 p r c i) (ec59007_1512_1_2532 p r c d i)

private theorem ec59007_1512_1_2572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (ec59007_1512_1_802 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_938 ec59007_1512_1_815) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2298 p r c d i ec59007_1512_1_815 (ec59007_1512_1_802 p r c d) (ec59007_1512_1_2197 p r c i) (ec59007_1512_1_2532 p r c d i)

private theorem ec59007_1512_1_2573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_802 p r c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_938 ec59007_1512_1_815) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2297 p r c d i ec59007_1512_1_815 (ec59007_1512_1_802 p r c d) (ec59007_1512_1_2197 p r c i) (ec59007_1512_1_2532 p r c d i)

private theorem ec59007_1512_1_2574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (ec59007_1512_1_802 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 ec59007_1512_1_810) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i ec59007_1512_1_810 (ec59007_1512_1_802 p r c d) (ec59007_1512_1_2198 p r c i) (ec59007_1512_1_2535 p r c d i)

private theorem ec59007_1512_1_2575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_802 p r c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_942 ec59007_1512_1_810) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2314 p r c d i ec59007_1512_1_810 (ec59007_1512_1_802 p r c d) (ec59007_1512_1_2198 p r c i) (ec59007_1512_1_2535 p r c d i)

private theorem ec59007_1512_1_2576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_810 (ec59007_1512_1_2198 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_810 (ec59007_1512_1_802 p r c d) (ec59007_1512_1_2198 p r c i) (ec59007_1512_1_2535 p r c d i)

private theorem ec59007_1512_1_2579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_703 (ec59007_1512_1_2133 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_703 (ec59007_1512_1_490 p) (ec59007_1512_1_2133 p d i) (ec59007_1512_1_2547 p r c d i)

private theorem ec59007_1512_1_2581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (ec59007_1512_1_484 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 ec59007_1512_1_669) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i ec59007_1512_1_669 (ec59007_1512_1_484 p) (ec59007_1512_1_2110 p d i) (ec59007_1512_1_2551 p d i)

private theorem ec59007_1512_1_2582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_669 (ec59007_1512_1_2110 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_669 (ec59007_1512_1_484 p) (ec59007_1512_1_2110 p d i) (ec59007_1512_1_2551 p d i)

private theorem ec59007_1512_1_2585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_802 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_813) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_813 (ec59007_1512_1_802 p r c d) (ec59007_1512_1_2219 p r c d i) (ec59007_1512_1_2540 p r c d i)

private theorem ec59007_1512_1_2586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_813 (ec59007_1512_1_2219 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_813 (ec59007_1512_1_802 p r c d) (ec59007_1512_1_2219 p r c d i) (ec59007_1512_1_2540 p r c d i)

private theorem ec59007_1512_1_2587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_802 p r c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_936 ec59007_1512_1_813) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2329 p r c d i ec59007_1512_1_813 (ec59007_1512_1_802 p r c d) (ec59007_1512_1_2219 p r c d i) (ec59007_1512_1_2540 p r c d i)

private theorem ec59007_1512_1_2592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_161 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_747) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_747 (ec59007_1512_1_161 p) (ec59007_1512_1_2148 p c i) (ec59007_1512_1_2564 p c i)

private theorem ec59007_1512_1_2593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_747 (ec59007_1512_1_2148 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_747 (ec59007_1512_1_161 p) (ec59007_1512_1_2148 p c i) (ec59007_1512_1_2564 p c i)

private theorem ec59007_1512_1_2595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (ec59007_1512_1_935 p r c) ec59007_1512_1_1527 → @LT.lt Real Real.instLT (ec59007_1512_1_802 p r c d) (ec59007_1512_1_935 p r c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add ec59007_1512_1_1402 ec59007_1512_1_1527) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2307 p r c d i (ec59007_1512_1_802 p r c d) (ec59007_1512_1_935 p r c) ec59007_1512_1_1402 ec59007_1512_1_1527 (ec59007_1512_1_2573 p r c d i)

private theorem ec59007_1512_1_2596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_935 p r c) ec59007_1512_1_1521 → @LT.lt Real Real.instLT (ec59007_1512_1_802 p r c d) (ec59007_1512_1_935 p r c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1411 ec59007_1512_1_1521) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2316 p r c d i (ec59007_1512_1_802 p r c d) (ec59007_1512_1_935 p r c) ec59007_1512_1_1411 ec59007_1512_1_1521 (ec59007_1512_1_2575 p r c d i)

private theorem ec59007_1512_1_2597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_650 (ec59007_1512_1_2098 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_650 (ec59007_1512_1_176 p) (ec59007_1512_1_2098 p d i) (ec59007_1512_1_2582 p d i)

private theorem ec59007_1512_1_2599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_176 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 ec59007_1512_1_650) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2203 p d i ec59007_1512_1_650 (ec59007_1512_1_176 p) (ec59007_1512_1_2098 p d i) (ec59007_1512_1_2582 p d i)

private theorem ec59007_1512_1_2602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_686 (ec59007_1512_1_2125 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_686 (ec59007_1512_1_161 p) (ec59007_1512_1_2125 p d i) (ec59007_1512_1_2579 p r c d i)

private theorem ec59007_1512_1_2604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_935 p r c) ec59007_1512_1_1531 → @LT.lt Real Real.instLT (ec59007_1512_1_802 p r c d) (ec59007_1512_1_935 p r c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1406 ec59007_1512_1_1531) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2334 p r c d i (ec59007_1512_1_802 p r c d) (ec59007_1512_1_935 p r c) ec59007_1512_1_1406 ec59007_1512_1_1531 (ec59007_1512_1_2587 p r c d i)

private theorem ec59007_1512_1_2606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_794 (ec59007_1512_1_2188 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_794 (ec59007_1512_1_490 p) (ec59007_1512_1_2188 p r c i) (ec59007_1512_1_2571 p r c d i)

private theorem ec59007_1512_1_2614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_793 (ec59007_1512_1_2189 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_793 (ec59007_1512_1_497 p) (ec59007_1512_1_2189 p r c i) (ec59007_1512_1_2576 p r c d i)

private theorem ec59007_1512_1_2615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_725 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_799) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_799 (ec59007_1512_1_725 r c d) (ec59007_1512_1_2192 p r c i) (ec59007_1512_1_2586 p r c d i)

private theorem ec59007_1512_1_2616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_799 (ec59007_1512_1_2192 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_799 (ec59007_1512_1_725 r c d) (ec59007_1512_1_2192 p r c i) (ec59007_1512_1_2586 p r c d i)

private theorem ec59007_1512_1_2617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_725 r c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_936 ec59007_1512_1_799) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2329 p r c d i ec59007_1512_1_799 (ec59007_1512_1_725 r c d) (ec59007_1512_1_2192 p r c i) (ec59007_1512_1_2586 p r c d i)

private theorem ec59007_1512_1_2619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_730 (ec59007_1512_1_2139 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_730 (ec59007_1512_1_627 p) (ec59007_1512_1_2139 p c i) (ec59007_1512_1_2593 p c i)

private theorem ec59007_1512_1_2620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_627 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_730) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_730 (ec59007_1512_1_627 p) (ec59007_1512_1_2139 p c i) (ec59007_1512_1_2593 p c i)

private theorem ec59007_1512_1_2624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_624 (ec59007_1512_1_2082 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_624 (ec59007_1512_1_946 p) (ec59007_1512_1_2082 p d i) (ec59007_1512_1_2597 p d i)

private theorem ec59007_1512_1_2625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_946 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 ec59007_1512_1_624) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2203 p d i ec59007_1512_1_624 (ec59007_1512_1_946 p) (ec59007_1512_1_2082 p d i) (ec59007_1512_1_2597 p d i)

private theorem ec59007_1512_1_2628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_627 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_849 ec59007_1512_1_669) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2231 p r c d i ec59007_1512_1_669 (ec59007_1512_1_627 p) (ec59007_1512_1_2111 p d i) (ec59007_1512_1_2602 p r c d i)

private theorem ec59007_1512_1_2630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_669 (ec59007_1512_1_2111 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_669 (ec59007_1512_1_627 p) (ec59007_1512_1_2111 p d i) (ec59007_1512_1_2602 p r c d i)

private theorem ec59007_1512_1_2634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_99 p i) ec59007_1512_1_1104 → @LE.le Real Real.instLE (ec59007_1512_1_627 p) (ec59007_1512_1_99 p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1292 ec59007_1512_1_1104) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2268 p c i (ec59007_1512_1_627 p) (ec59007_1512_1_99 p i) ec59007_1512_1_1292 ec59007_1512_1_1104 (ec59007_1512_1_2620 p c i)

private theorem ec59007_1512_1_2635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec59007_1512_1_725 r c d))) (Nat.mul (nat_lit 3) ec59007_1512_1_1393) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2336 p r c d i (ec59007_1512_1_725 r c d) ec59007_1512_1_1393 (nat_lit 3) (ec59007_1512_1_2617 p r c d i)

private theorem ec59007_1512_1_2636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_480 r) ec59007_1512_1_1091 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_725 r c d) (ec59007_1512_1_480 r)) (Nat.add ec59007_1512_1_1395 ec59007_1512_1_1091) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2338 p r c d i (ec59007_1512_1_725 r c d) (ec59007_1512_1_480 r) ec59007_1512_1_1395 ec59007_1512_1_1091 (ec59007_1512_1_2615 p r c d i)

private theorem ec59007_1512_1_2637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_176 p)) ec59007_1512_1_1156 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_946 p) (ec59007_1512_1_176 p))) (Nat.add ec59007_1512_1_1154 ec59007_1512_1_1156) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2208 p d i (ec59007_1512_1_946 p) (ec59007_1512_1_176 p) ec59007_1512_1_1154 ec59007_1512_1_1156 (ec59007_1512_1_2625 p d i)

private theorem ec59007_1512_1_2639 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_783 (ec59007_1512_1_2181 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_783 (ec59007_1512_1_161 p) (ec59007_1512_1_2181 p r c i) (ec59007_1512_1_2606 p r c d i)

private theorem ec59007_1512_1_2642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_615 (ec59007_1512_1_2058 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_615 (ec59007_1512_1_1076 p) (ec59007_1512_1_2058 p d i) (ec59007_1512_1_2624 p d i)

private theorem ec59007_1512_1_2643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (ec59007_1512_1_1076 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 ec59007_1512_1_615) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i ec59007_1512_1_615 (ec59007_1512_1_1076 p) (ec59007_1512_1_2058 p d i) (ec59007_1512_1_2624 p d i)

private theorem ec59007_1512_1_2644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (ec59007_1512_1_99 p i) ec59007_1512_1_1056 → @LE.le Real Real.instLE (ec59007_1512_1_627 p) (ec59007_1512_1_99 p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1185 ec59007_1512_1_1056) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2239 p r c d i (ec59007_1512_1_627 p) (ec59007_1512_1_99 p i) ec59007_1512_1_1185 ec59007_1512_1_1056 (ec59007_1512_1_2628 p r c d i)

private theorem ec59007_1512_1_2647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_779 (ec59007_1512_1_2180 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_779 (ec59007_1512_1_490 p) (ec59007_1512_1_2180 p r c i) (ec59007_1512_1_2614 p r c d i)

private theorem ec59007_1512_1_2650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_710 (ec59007_1512_1_2129 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_710 (ec59007_1512_1_484 p) (ec59007_1512_1_2129 p c i) (ec59007_1512_1_2619 p c i)

private theorem ec59007_1512_1_2651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_484 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_710) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_710 (ec59007_1512_1_484 p) (ec59007_1512_1_2129 p c i) (ec59007_1512_1_2619 p c i)

private theorem ec59007_1512_1_2656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_650 (ec59007_1512_1_2095 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_650 (ec59007_1512_1_484 p) (ec59007_1512_1_2095 p d i) (ec59007_1512_1_2630 p r c d i)

private theorem ec59007_1512_1_2657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (ec59007_1512_1_484 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_849 ec59007_1512_1_650) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2232 p r c d i ec59007_1512_1_650 (ec59007_1512_1_484 p) (ec59007_1512_1_2095 p d i) (ec59007_1512_1_2630 p r c d i)

private theorem ec59007_1512_1_2658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_784 (ec59007_1512_1_2182 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_784 (ec59007_1512_1_490 p) (ec59007_1512_1_2182 p r c i) (ec59007_1512_1_2616 p r c d i)

private theorem ec59007_1512_1_2662 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_621 r c) ec59007_1512_1_1058 → @LT.lt Real Real.instLT (ec59007_1512_1_741 r c d) (ec59007_1512_1_621 r c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1407 ec59007_1512_1_1058) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2334 p r c d i (ec59007_1512_1_741 r c d) (ec59007_1512_1_621 r c) ec59007_1512_1_1407 ec59007_1512_1_1058 (ec59007_1512_1_2635 p r c d i)

private theorem ec59007_1512_1_2664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_595 (ec59007_1512_1_2037 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_595 (ec59007_1512_1_493 p) (ec59007_1512_1_2037 p d i) (ec59007_1512_1_2642 p d i)

private theorem ec59007_1512_1_2670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_176 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_685) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_685 (ec59007_1512_1_176 p) (ec59007_1512_1_2119 p c i) (ec59007_1512_1_2650 p c i)

private theorem ec59007_1512_1_2671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_685 (ec59007_1512_1_2119 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_685 (ec59007_1512_1_176 p) (ec59007_1512_1_2119 p c i) (ec59007_1512_1_2650 p c i)

private theorem ec59007_1512_1_2672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_685) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_685 (ec59007_1512_1_176 p) (ec59007_1512_1_2119 p c i) (ec59007_1512_1_2650 p c i)

private theorem ec59007_1512_1_2673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_624 (ec59007_1512_1_2090 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_624 (ec59007_1512_1_176 p) (ec59007_1512_1_2090 p d i) (ec59007_1512_1_2656 p r c d i)

private theorem ec59007_1512_1_2674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_176 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_849 ec59007_1512_1_624) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2231 p r c d i ec59007_1512_1_624 (ec59007_1512_1_176 p) (ec59007_1512_1_2090 p d i) (ec59007_1512_1_2656 p r c d i)

private theorem ec59007_1512_1_2676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_627 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_938 ec59007_1512_1_773) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2297 p r c d i ec59007_1512_1_773 (ec59007_1512_1_627 p) (ec59007_1512_1_2172 p r c i) (ec59007_1512_1_2639 p r c d i)

private theorem ec59007_1512_1_2677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_773 (ec59007_1512_1_2172 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_773 (ec59007_1512_1_627 p) (ec59007_1512_1_2172 p r c i) (ec59007_1512_1_2639 p r c d i)

private theorem ec59007_1512_1_2681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_771 (ec59007_1512_1_2173 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_771 (ec59007_1512_1_161 p) (ec59007_1512_1_2173 p r c i) (ec59007_1512_1_2647 p r c d i)

private theorem ec59007_1512_1_2685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_571 (ec59007_1512_1_2015 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_571 (ec59007_1512_1_59 p) (ec59007_1512_1_2015 p d i) (ec59007_1512_1_2664 p d i)

private theorem ec59007_1512_1_2689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_769 (ec59007_1512_1_2176 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_769 (ec59007_1512_1_161 p) (ec59007_1512_1_2176 p r c i) (ec59007_1512_1_2658 p r c d i)

private theorem ec59007_1512_1_2696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_946 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_668) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_668 (ec59007_1512_1_946 p) (ec59007_1512_1_2096 p c i) (ec59007_1512_1_2671 p c i)

private theorem ec59007_1512_1_2697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_668 (ec59007_1512_1_2096 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_668 (ec59007_1512_1_946 p) (ec59007_1512_1_2096 p c i) (ec59007_1512_1_2671 p c i)

private theorem ec59007_1512_1_2698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_946 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_849 ec59007_1512_1_615) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2231 p r c d i ec59007_1512_1_615 (ec59007_1512_1_946 p) (ec59007_1512_1_2070 p d i) (ec59007_1512_1_2673 p r c d i)

private theorem ec59007_1512_1_2700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_615 (ec59007_1512_1_2070 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_615 (ec59007_1512_1_946 p) (ec59007_1512_1_2070 p d i) (ec59007_1512_1_2673 p r c d i)

private theorem ec59007_1512_1_2701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (ec59007_1512_1_99 p i) ec59007_1512_1_1197 → @LE.le Real Real.instLE (ec59007_1512_1_627 p) (ec59007_1512_1_99 p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add ec59007_1512_1_1381 ec59007_1512_1_1197) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2300 p r c d i (ec59007_1512_1_627 p) (ec59007_1512_1_99 p i) ec59007_1512_1_1381 ec59007_1512_1_1197 (ec59007_1512_1_2676 p r c d i)

private theorem ec59007_1512_1_2706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_535 (ec59007_1512_1_1992 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_535 (ec59007_1512_1_501 p) (ec59007_1512_1_1992 p d i) (ec59007_1512_1_2685 p d i)

private theorem ec59007_1512_1_2708 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_83 p) (ec59007_1512_1_738 r c d)) (Nat.add ec59007_1512_1_1264 ec59007_1512_1_1291) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2537 p r c d i (ec59007_1512_1_2475 p r c d i)

private theorem ec59007_1512_1_2712 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (ec59007_1512_1_484 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_938 ec59007_1512_1_758) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2298 p r c d i ec59007_1512_1_758 (ec59007_1512_1_484 p) (ec59007_1512_1_2162 p r c i) (ec59007_1512_1_2677 p r c d i)

private theorem ec59007_1512_1_2714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_758 (ec59007_1512_1_2162 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_758 (ec59007_1512_1_484 p) (ec59007_1512_1_2162 p r c i) (ec59007_1512_1_2677 p r c d i)

private theorem ec59007_1512_1_2715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_627 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_942 ec59007_1512_1_762) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2314 p r c d i ec59007_1512_1_762 (ec59007_1512_1_627 p) (ec59007_1512_1_2163 p r c i) (ec59007_1512_1_2681 p r c d i)

private theorem ec59007_1512_1_2716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_762 (ec59007_1512_1_2163 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_762 (ec59007_1512_1_627 p) (ec59007_1512_1_2163 p r c i) (ec59007_1512_1_2681 p r c d i)

private theorem ec59007_1512_1_2719 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_176 p)) ec59007_1512_1_1158 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_946 p) (ec59007_1512_1_176 p))) (Nat.add ec59007_1512_1_1149 ec59007_1512_1_1158) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2235 p r c d i (ec59007_1512_1_946 p) (ec59007_1512_1_176 p) ec59007_1512_1_1149 ec59007_1512_1_1158 (ec59007_1512_1_2698 p r c d i)

private theorem ec59007_1512_1_2721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_176 p)) ec59007_1512_1_1244 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_946 p) (ec59007_1512_1_176 p))) (Nat.add ec59007_1512_1_1232 ec59007_1512_1_1244) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2269 p c i (ec59007_1512_1_946 p) (ec59007_1512_1_176 p) ec59007_1512_1_1232 ec59007_1512_1_1244 (ec59007_1512_1_2696 p c i)

private theorem ec59007_1512_1_2722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_760 (ec59007_1512_1_2168 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_760 (ec59007_1512_1_627 p) (ec59007_1512_1_2168 p r c i) (ec59007_1512_1_2689 p r c d i)

private theorem ec59007_1512_1_2723 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_627 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_936 ec59007_1512_1_760) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2329 p r c d i ec59007_1512_1_760 (ec59007_1512_1_627 p) (ec59007_1512_1_2168 p r c i) (ec59007_1512_1_2689 p r c d i)

private theorem ec59007_1512_1_2725 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_595 (ec59007_1512_1_2040 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_595 (ec59007_1512_1_1076 p) (ec59007_1512_1_2040 p d i) (ec59007_1512_1_2700 p r c d i)

private theorem ec59007_1512_1_2726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (ec59007_1512_1_1076 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_849 ec59007_1512_1_595) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2232 p r c d i ec59007_1512_1_595 (ec59007_1512_1_1076 p) (ec59007_1512_1_2040 p d i) (ec59007_1512_1_2700 p r c d i)

private theorem ec59007_1512_1_2730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_643 (ec59007_1512_1_2076 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_643 (ec59007_1512_1_1076 p) (ec59007_1512_1_2076 p c i) (ec59007_1512_1_2697 p c i)

private theorem ec59007_1512_1_2731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_1076 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_643) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_643 (ec59007_1512_1_1076 p) (ec59007_1512_1_2076 p c i) (ec59007_1512_1_2697 p c i)

private theorem ec59007_1512_1_2732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_1076 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_643) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_643 (ec59007_1512_1_1076 p) (ec59007_1512_1_2076 p c i) (ec59007_1512_1_2697 p c i)

private theorem ec59007_1512_1_2733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_504 (ec59007_1512_1_1977 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_504 (ec59007_1512_1_99 p i) (ec59007_1512_1_1977 p d) (ec59007_1512_1_2706 p d i)

private theorem ec59007_1512_1_2734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (ec59007_1512_1_99 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 ec59007_1512_1_504) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i ec59007_1512_1_504 (ec59007_1512_1_99 p i) (ec59007_1512_1_1977 p d) (ec59007_1512_1_2706 p d i)

private theorem ec59007_1512_1_2735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_99 p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 ec59007_1512_1_504) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2203 p d i ec59007_1512_1_504 (ec59007_1512_1_99 p i) (ec59007_1512_1_1977 p d) (ec59007_1512_1_2706 p d i)

private theorem ec59007_1512_1_2738 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_99 p i) ec59007_1512_1_1175 → @LE.le Real Real.instLE (ec59007_1512_1_627 p) (ec59007_1512_1_99 p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1364 ec59007_1512_1_1175) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2319 p r c d i (ec59007_1512_1_627 p) (ec59007_1512_1_99 p i) ec59007_1512_1_1364 ec59007_1512_1_1175 (ec59007_1512_1_2715 p r c d i)

private theorem ec59007_1512_1_2740 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_453 p d) ec59007_1512_1_508) ec59007_1512_1_1442 → @LE.le Real Real.instLE (ec59007_1512_1_99 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_453 p d) ec59007_1512_1_508) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1073 ec59007_1512_1_1442) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2213 p d i (ec59007_1512_1_99 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_453 p d) ec59007_1512_1_508) ec59007_1512_1_1073 ec59007_1512_1_1442 (ec59007_1512_1_2735 p d i)

private theorem ec59007_1512_1_2743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_571 (ec59007_1512_1_2009 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_571 (ec59007_1512_1_493 p) (ec59007_1512_1_2009 p d i) (ec59007_1512_1_2725 p r c d i)

private theorem ec59007_1512_1_2745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_489 (ec59007_1512_1_1946 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_489 (ec59007_1512_1_543 p) (ec59007_1512_1_1946 p d) (ec59007_1512_1_2733 p d i)

private theorem ec59007_1512_1_2748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_749 (ec59007_1512_1_2154 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_749 (ec59007_1512_1_176 p) (ec59007_1512_1_2154 p r c i) (ec59007_1512_1_2714 p r c d i)

private theorem ec59007_1512_1_2750 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_176 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_938 ec59007_1512_1_749) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2297 p r c d i ec59007_1512_1_749 (ec59007_1512_1_176 p) (ec59007_1512_1_2154 p r c i) (ec59007_1512_1_2714 p r c d i)

private theorem ec59007_1512_1_2751 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_99 p i) ec59007_1512_1_1180 → @LE.le Real Real.instLE (ec59007_1512_1_627 p) (ec59007_1512_1_99 p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1366 ec59007_1512_1_1180) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2335 p r c d i (ec59007_1512_1_627 p) (ec59007_1512_1_99 p i) ec59007_1512_1_1366 ec59007_1512_1_1180 (ec59007_1512_1_2723 p r c d i)

private theorem ec59007_1512_1_2752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_161 p) ec59007_1512_1_1309 → @Eq Real (ec59007_1512_1_161 p) (ec59007_1512_1_1076 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1204 ec59007_1512_1_1309) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2265 p c i (ec59007_1512_1_1076 p) (ec59007_1512_1_161 p) ec59007_1512_1_1204 ec59007_1512_1_1309 (ec59007_1512_1_2731 p c i)

private theorem ec59007_1512_1_2753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_744 (ec59007_1512_1_2152 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_744 (ec59007_1512_1_484 p) (ec59007_1512_1_2152 p r c i) (ec59007_1512_1_2716 p r c d i)

private theorem ec59007_1512_1_2754 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (ec59007_1512_1_484 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 ec59007_1512_1_744) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i ec59007_1512_1_744 (ec59007_1512_1_484 p) (ec59007_1512_1_2152 p r c i) (ec59007_1512_1_2716 p r c d i)

private theorem ec59007_1512_1_2756 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_83 p) (ec59007_1512_1_484 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1238 ec59007_1512_1_1179) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2479 p d i (ec59007_1512_1_2581 p d i)

private theorem ec59007_1512_1_2758 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_625 (ec59007_1512_1_2068 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_625 (ec59007_1512_1_51 p) (ec59007_1512_1_2068 p c i) (ec59007_1512_1_2730 p c i)

private theorem ec59007_1512_1_2759 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_51 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_625) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_625 (ec59007_1512_1_51 p) (ec59007_1512_1_2068 p c i) (ec59007_1512_1_2730 p c i)

private theorem ec59007_1512_1_2761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_752 (ec59007_1512_1_2159 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_752 (ec59007_1512_1_484 p) (ec59007_1512_1_2159 p r c i) (ec59007_1512_1_2722 p r c d i)

private theorem ec59007_1512_1_2762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_484 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_752) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_752 (ec59007_1512_1_484 p) (ec59007_1512_1_2159 p r c i) (ec59007_1512_1_2722 p r c d i)

private theorem ec59007_1512_1_2767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_465 (ec59007_1512_1_1917 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_465 (ec59007_1512_1_502 p) (ec59007_1512_1_1917 p d) (ec59007_1512_1_2745 p d i)

private theorem ec59007_1512_1_2769 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_535 (ec59007_1512_1_1996 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_535 (ec59007_1512_1_59 p) (ec59007_1512_1_1996 p d i) (ec59007_1512_1_2743 p r c d i)

private theorem ec59007_1512_1_2773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_603 (ec59007_1512_1_2057 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_603 (ec59007_1512_1_493 p) (ec59007_1512_1_2057 p c i) (ec59007_1512_1_2758 p c i)

private theorem ec59007_1512_1_2775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_493 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_603) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_603 (ec59007_1512_1_493 p) (ec59007_1512_1_2057 p c i) (ec59007_1512_1_2758 p c i)

private theorem ec59007_1512_1_2777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_729 (ec59007_1512_1_2138 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_729 (ec59007_1512_1_946 p) (ec59007_1512_1_2138 p r c i) (ec59007_1512_1_2748 p r c d i)

private theorem ec59007_1512_1_2778 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_946 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_938 ec59007_1512_1_729) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2297 p r c d i ec59007_1512_1_729 (ec59007_1512_1_946 p) (ec59007_1512_1_2138 p r c i) (ec59007_1512_1_2748 p r c d i)

private theorem ec59007_1512_1_2780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_734 (ec59007_1512_1_2146 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_734 (ec59007_1512_1_176 p) (ec59007_1512_1_2146 p r c i) (ec59007_1512_1_2753 p r c d i)

private theorem ec59007_1512_1_2785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_434 (ec59007_1512_1_1859 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_434 (ec59007_1512_1_547 p) (ec59007_1512_1_1859 p d) (ec59007_1512_1_2767 p d i)

private theorem ec59007_1512_1_2792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_504 (ec59007_1512_1_1970 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_504 (ec59007_1512_1_501 p) (ec59007_1512_1_1970 p d i) (ec59007_1512_1_2769 p r c d i)

private theorem ec59007_1512_1_2794 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_732 (ec59007_1512_1_2147 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_732 (ec59007_1512_1_176 p) (ec59007_1512_1_2147 p r c i) (ec59007_1512_1_2761 p r c d i)

private theorem ec59007_1512_1_2798 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_176 p) ec59007_1512_1_1245 → @LE.le Real Real.instLE (ec59007_1512_1_493 p) (ec59007_1512_1_176 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1177 ec59007_1512_1_1245) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2268 p c i (ec59007_1512_1_493 p) (ec59007_1512_1_176 p) ec59007_1512_1_1177 ec59007_1512_1_1245 (ec59007_1512_1_2775 p c i)

private theorem ec59007_1512_1_2800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_589 (ec59007_1512_1_2045 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_589 (ec59007_1512_1_59 p) (ec59007_1512_1_2045 p c i) (ec59007_1512_1_2773 p c i)

private theorem ec59007_1512_1_2804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_397 (ec59007_1512_1_1648 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_397 (ec59007_1512_1_822 p) (ec59007_1512_1_1648 p d) (ec59007_1512_1_2785 p d i)

private theorem ec59007_1512_1_2806 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_176 p)) ec59007_1512_1_1355 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_946 p) (ec59007_1512_1_176 p))) (Nat.add ec59007_1512_1_1335 ec59007_1512_1_1355) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2301 p r c d i (ec59007_1512_1_946 p) (ec59007_1512_1_176 p) ec59007_1512_1_1335 ec59007_1512_1_1355 (ec59007_1512_1_2778 p r c d i)

private theorem ec59007_1512_1_2811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_489 (ec59007_1512_1_1937 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_489 (ec59007_1512_1_543 p) (ec59007_1512_1_1937 p d i) (ec59007_1512_1_2792 p r c d i)

private theorem ec59007_1512_1_2814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_706 (ec59007_1512_1_2117 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_706 (ec59007_1512_1_1076 p) (ec59007_1512_1_2117 p r c i) (ec59007_1512_1_2777 p r c d i)

private theorem ec59007_1512_1_2815 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (ec59007_1512_1_1076 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_938 ec59007_1512_1_706) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2298 p r c d i ec59007_1512_1_706 (ec59007_1512_1_1076 p) (ec59007_1512_1_2117 p r c i) (ec59007_1512_1_2777 p r c d i)

private theorem ec59007_1512_1_2816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_704 (ec59007_1512_1_2131 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_704 (ec59007_1512_1_946 p) (ec59007_1512_1_2131 p r c i) (ec59007_1512_1_2780 p r c d i)

private theorem ec59007_1512_1_2823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (ec59007_1512_1_185 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 ec59007_1512_1_351) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i ec59007_1512_1_351 (ec59007_1512_1_185 d) (ec59007_1512_1_1569 p d) (ec59007_1512_1_2804 p d i)

private theorem ec59007_1512_1_2824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_351 (ec59007_1512_1_1569 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_351 (ec59007_1512_1_185 d) (ec59007_1512_1_1569 p d) (ec59007_1512_1_2804 p d i)

private theorem ec59007_1512_1_2827 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_495 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_572) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_572 (ec59007_1512_1_495 p) (ec59007_1512_1_2014 p c i) (ec59007_1512_1_2800 p c i)

private theorem ec59007_1512_1_2829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_572 (ec59007_1512_1_2014 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_572 (ec59007_1512_1_495 p) (ec59007_1512_1_2014 p c i) (ec59007_1512_1_2800 p c i)

private theorem ec59007_1512_1_2832 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_708 (ec59007_1512_1_2134 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_708 (ec59007_1512_1_946 p) (ec59007_1512_1_2134 p r c i) (ec59007_1512_1_2794 p r c d i)

private theorem ec59007_1512_1_2834 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_465 (ec59007_1512_1_1919 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_465 (ec59007_1512_1_99 p i) (ec59007_1512_1_1919 p d) (ec59007_1512_1_2811 p r c d i)

private theorem ec59007_1512_1_2835 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_99 p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_849 ec59007_1512_1_465) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2231 p r c d i ec59007_1512_1_465 (ec59007_1512_1_99 p i) (ec59007_1512_1_1919 p d) (ec59007_1512_1_2811 p r c d i)

private theorem ec59007_1512_1_2836 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (ec59007_1512_1_99 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_849 ec59007_1512_1_465) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2232 p r c d i ec59007_1512_1_465 (ec59007_1512_1_99 p i) (ec59007_1512_1_1919 p d) (ec59007_1512_1_2811 p r c d i)

private theorem ec59007_1512_1_2838 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_312 (ec59007_1512_1_1482 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_312 (ec59007_1512_1_453 p d) (ec59007_1512_1_1482 p) (ec59007_1512_1_2824 p d i)

private theorem ec59007_1512_1_2839 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_453 p d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_811 ec59007_1512_1_312) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2203 p d i ec59007_1512_1_312 (ec59007_1512_1_453 p d) (ec59007_1512_1_1482 p) (ec59007_1512_1_2824 p d i)

private theorem ec59007_1512_1_2840 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) (ec59007_1512_1_453 p d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 ec59007_1512_1_312) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i ec59007_1512_1_312 (ec59007_1512_1_453 p d) (ec59007_1512_1_1482 p) (ec59007_1512_1_2824 p d i)

private theorem ec59007_1512_1_2847 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_682 (ec59007_1512_1_2109 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_682 (ec59007_1512_1_51 p) (ec59007_1512_1_2109 p r c i) (ec59007_1512_1_2814 p r c d i)

private theorem ec59007_1512_1_2849 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_51 p) ec59007_1512_1_1193 → @Eq Real (ec59007_1512_1_51 p) (ec59007_1512_1_495 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1142 ec59007_1512_1_1193) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2265 p c i (ec59007_1512_1_495 p) (ec59007_1512_1_51 p) ec59007_1512_1_1142 ec59007_1512_1_1193 (ec59007_1512_1_2827 p c i)

private theorem ec59007_1512_1_2851 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_684 (ec59007_1512_1_2106 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_684 (ec59007_1512_1_1076 p) (ec59007_1512_1_2106 p r c i) (ec59007_1512_1_2816 p r c d i)

private theorem ec59007_1512_1_2854 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_554 (ec59007_1512_1_1994 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_554 (ec59007_1512_1_501 p) (ec59007_1512_1_1994 p c i) (ec59007_1512_1_2829 p c i)

private theorem ec59007_1512_1_2855 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_501 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_554) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_554 (ec59007_1512_1_501 p) (ec59007_1512_1_1994 p c i) (ec59007_1512_1_2829 p c i)

private theorem ec59007_1512_1_2859 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (ec59007_1512_1_802 p r c d) ec59007_1512_1_1241 → @LT.lt Real Real.instLT (ec59007_1512_1_99 p i) (ec59007_1512_1_802 p r c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1045 ec59007_1512_1_1241) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2238 p r c d i (ec59007_1512_1_99 p i) (ec59007_1512_1_802 p r c d) ec59007_1512_1_1045 ec59007_1512_1_1241 (ec59007_1512_1_2835 p r c d i)

private theorem ec59007_1512_1_2860 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_83 p) (ec59007_1512_1_484 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1354 ec59007_1512_1_1248) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2510 p c i (ec59007_1512_1_2651 p c i)

private theorem ec59007_1512_1_2862 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_434 (ec59007_1512_1_1873 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_434 (ec59007_1512_1_502 p) (ec59007_1512_1_1873 p d) (ec59007_1512_1_2834 p r c d i)

private theorem ec59007_1512_1_2866 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_217 (ec59007_1512_1_1270 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_217 (ec59007_1512_1_533 p) (ec59007_1512_1_1270 p) (ec59007_1512_1_2838 p d i)

private theorem ec59007_1512_1_2867 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) ec59007_1512_1_508 ec59007_1512_1_899 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_453 p d) ec59007_1512_1_508) (Nat.add ec59007_1512_1_944 ec59007_1512_1_899) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2205 p d i (ec59007_1512_1_453 p d) ec59007_1512_1_508 ec59007_1512_1_944 ec59007_1512_1_899 (ec59007_1512_1_2840 p d i)

private theorem ec59007_1512_1_2870 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_683 (ec59007_1512_1_2112 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_683 (ec59007_1512_1_1076 p) (ec59007_1512_1_2112 p r c i) (ec59007_1512_1_2832 p r c d i)

private theorem ec59007_1512_1_2872 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (ec59007_1512_1_126 p (ec59007_1512_1_185 d)) ec59007_1512_1_1571 → @Eq Real (ec59007_1512_1_453 p d) (ec59007_1512_1_126 p (ec59007_1512_1_185 d)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_939 ec59007_1512_1_1571) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2210 p d i (ec59007_1512_1_453 p d) (ec59007_1512_1_126 p (ec59007_1512_1_185 d)) ec59007_1512_1_939 ec59007_1512_1_1571 (ec59007_1512_1_2839 p d i)

private theorem ec59007_1512_1_2876 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_543 p) ec59007_1512_1_1112 → @Eq Real (ec59007_1512_1_543 p) (ec59007_1512_1_501 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1137 ec59007_1512_1_1112) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2265 p c i (ec59007_1512_1_501 p) (ec59007_1512_1_543 p) ec59007_1512_1_1137 ec59007_1512_1_1112 (ec59007_1512_1_2855 p c i)

private theorem ec59007_1512_1_2877 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_520 (ec59007_1512_1_1964 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_520 (ec59007_1512_1_543 p) (ec59007_1512_1_1964 p c i) (ec59007_1512_1_2854 p c i)

private theorem ec59007_1512_1_2878 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_543 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_520) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_520 (ec59007_1512_1_543 p) (ec59007_1512_1_1964 p c i) (ec59007_1512_1_2854 p c i)

private theorem ec59007_1512_1_2886 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) ec59007_1512_1_159 (ec59007_1512_1_945 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2200 p d i ec59007_1512_1_159 (ec59007_1512_1_574 p) (ec59007_1512_1_945 p) (ec59007_1512_1_2866 p d i)

private theorem ec59007_1512_1_2888 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_397 (ec59007_1512_1_1804 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_397 (ec59007_1512_1_547 p) (ec59007_1512_1_1804 p d) (ec59007_1512_1_2862 p r c d i)

private theorem ec59007_1512_1_2892 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_666 (ec59007_1512_1_2093 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_666 (ec59007_1512_1_493 p) (ec59007_1512_1_2093 p r c i) (ec59007_1512_1_2847 p r c d i)

private theorem ec59007_1512_1_2897 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_674 (ec59007_1512_1_2094 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_674 (ec59007_1512_1_51 p) (ec59007_1512_1_2094 p r c i) (ec59007_1512_1_2851 p r c d i)

private theorem ec59007_1512_1_2898 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_83 p) (ec59007_1512_1_484 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1257 ec59007_1512_1_1172) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2536 p r c d i (ec59007_1512_1_2657 p r c d i)

private theorem ec59007_1512_1_2907 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_670 (ec59007_1512_1_2100 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_670 (ec59007_1512_1_51 p) (ec59007_1512_1_2100 p r c i) (ec59007_1512_1_2870 p r c d i)

private theorem ec59007_1512_1_2908 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i)) ec59007_1512_1_488 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_811 ec59007_1512_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2202 p d i ec59007_1512_1_79 ec59007_1512_1_488 (ec59007_1512_1_701 p) (ec59007_1512_1_2886 p d i)

private theorem ec59007_1512_1_2914 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_99 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_483) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_483 (ec59007_1512_1_99 p i) (ec59007_1512_1_1943 p c) (ec59007_1512_1_2877 p c i)

private theorem ec59007_1512_1_2915 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_99 p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_483) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_483 (ec59007_1512_1_99 p i) (ec59007_1512_1_1943 p c) (ec59007_1512_1_2877 p c i)

private theorem ec59007_1512_1_2916 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_483 (ec59007_1512_1_1943 p c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_483 (ec59007_1512_1_99 p i) (ec59007_1512_1_1943 p c) (ec59007_1512_1_2877 p c i)

private theorem ec59007_1512_1_2918 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_351 (ec59007_1512_1_1538 p d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_351 (ec59007_1512_1_822 p) (ec59007_1512_1_1538 p d) (ec59007_1512_1_2888 p r c d i)

private theorem ec59007_1512_1_2927 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_638 (ec59007_1512_1_2088 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_638 (ec59007_1512_1_59 p) (ec59007_1512_1_2088 p r c i) (ec59007_1512_1_2892 p r c d i)

private theorem ec59007_1512_1_2932 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec59007_1512_1_488) (Nat.mul (nat_lit 2) ec59007_1512_1_885) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2206 p d i ec59007_1512_1_488 ec59007_1512_1_885 (nat_lit 2) (ec59007_1512_1_2908 p d i)

private theorem ec59007_1512_1_2936 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_642 (ec59007_1512_1_2087 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_642 (ec59007_1512_1_493 p) (ec59007_1512_1_2087 p r c i) (ec59007_1512_1_2897 p r c d i)

private theorem ec59007_1512_1_2940 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (ec59007_1512_1_185 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_849 ec59007_1512_1_312) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2232 p r c d i ec59007_1512_1_312 (ec59007_1512_1_185 d) (ec59007_1512_1_1482 p) (ec59007_1512_1_2918 p r c d i)

private theorem ec59007_1512_1_2941 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_312 (ec59007_1512_1_1482 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_312 (ec59007_1512_1_185 d) (ec59007_1512_1_1482 p) (ec59007_1512_1_2918 p r c d i)

private theorem ec59007_1512_1_2944 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_452 p c) ec59007_1512_1_508) ec59007_1512_1_1490 → @LE.le Real Real.instLE (ec59007_1512_1_99 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_452 p c) ec59007_1512_1_508) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1100 ec59007_1512_1_1490) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2268 p c i (ec59007_1512_1_99 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_452 p c) ec59007_1512_1_508) ec59007_1512_1_1100 ec59007_1512_1_1490 (ec59007_1512_1_2915 p c i)

private theorem ec59007_1512_1_2945 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_502 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_471) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_471 (ec59007_1512_1_502 p) (ec59007_1512_1_1916 p c) (ec59007_1512_1_2916 p c i)

private theorem ec59007_1512_1_2946 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_471 (ec59007_1512_1_1916 p c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_471 (ec59007_1512_1_502 p) (ec59007_1512_1_1916 p c) (ec59007_1512_1_2916 p c i)

private theorem ec59007_1512_1_2951 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_641 (ec59007_1512_1_2091 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_641 (ec59007_1512_1_493 p) (ec59007_1512_1_2091 p r c i) (ec59007_1512_1_2907 p r c d i)

private theorem ec59007_1512_1_2961 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_946 p) (ec59007_1512_1_176 p))) (Nat.add ec59007_1512_1_1154 ec59007_1512_1_1156) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2637 p d i (ec59007_1512_1_2599 p d i)

private theorem ec59007_1512_1_2964 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_217 (ec59007_1512_1_1270 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_217 (ec59007_1512_1_533 p) (ec59007_1512_1_1270 p) (ec59007_1512_1_2941 p r c d i)

private theorem ec59007_1512_1_2965 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) ec59007_1512_1_511 ec59007_1512_1_924 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_185 d) ec59007_1512_1_511) (Nat.add ec59007_1512_1_962 ec59007_1512_1_924) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2241 p r c d i (ec59007_1512_1_185 d) ec59007_1512_1_511 ec59007_1512_1_962 ec59007_1512_1_924 (ec59007_1512_1_2940 p r c d i)

private theorem ec59007_1512_1_2969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_630 (ec59007_1512_1_2078 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_630 (ec59007_1512_1_495 p) (ec59007_1512_1_2078 p r c i) (ec59007_1512_1_2927 p r c d i)

private theorem ec59007_1512_1_2972 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_547 p) ec59007_1512_1_1069 → @Eq Real (ec59007_1512_1_547 p) (ec59007_1512_1_502 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1093 ec59007_1512_1_1069) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2265 p c i (ec59007_1512_1_502 p) (ec59007_1512_1_547 p) ec59007_1512_1_1093 ec59007_1512_1_1069 (ec59007_1512_1_2945 p c i)

private theorem ec59007_1512_1_2973 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_629 (ec59007_1512_1_2079 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_629 (ec59007_1512_1_59 p) (ec59007_1512_1_2079 p r c i) (ec59007_1512_1_2936 p r c d i)

private theorem ec59007_1512_1_2976 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_547 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_448) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_448 (ec59007_1512_1_547 p) (ec59007_1512_1_1860 p c) (ec59007_1512_1_2946 p c i)

private theorem ec59007_1512_1_2977 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_448 (ec59007_1512_1_1860 p c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_448 (ec59007_1512_1_547 p) (ec59007_1512_1_1860 p c) (ec59007_1512_1_2946 p c i)

private theorem ec59007_1512_1_2987 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) ec59007_1512_1_159 (ec59007_1512_1_945 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2234 p r c d i ec59007_1512_1_159 (ec59007_1512_1_574 p) (ec59007_1512_1_945 p) (ec59007_1512_1_2964 p r c d i)

private theorem ec59007_1512_1_2992 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_626 (ec59007_1512_1_2085 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_626 (ec59007_1512_1_59 p) (ec59007_1512_1_2085 p r c i) (ec59007_1512_1_2951 p r c d i)

private theorem ec59007_1512_1_2993 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (ec59007_1512_1_1076 p) ec59007_1512_1_1133 → @Eq Real (ec59007_1512_1_1076 p) (ec59007_1512_1_1040 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1603 ec59007_1512_1_1133) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2209 p d i (ec59007_1512_1_1040 p) (ec59007_1512_1_1076 p) ec59007_1512_1_1603 ec59007_1512_1_1133 (ec59007_1512_1_2961 p d i)

private theorem ec59007_1512_1_3001 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_196 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_414) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_414 (ec59007_1512_1_196 c) (ec59007_1512_1_1830 p c) (ec59007_1512_1_2977 p c i)

private theorem ec59007_1512_1_3003 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_414 (ec59007_1512_1_1830 p c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_414 (ec59007_1512_1_196 c) (ec59007_1512_1_1830 p c) (ec59007_1512_1_2977 p c i)

private theorem ec59007_1512_1_3011 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_613 (ec59007_1512_1_2066 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_613 (ec59007_1512_1_501 p) (ec59007_1512_1_2066 p r c i) (ec59007_1512_1_2969 p r c d i)

private theorem ec59007_1512_1_3012 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_83 p) (ec59007_1512_1_484 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add ec59007_1512_1_1418 ec59007_1512_1_1368) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2560 p r c d i (ec59007_1512_1_2712 p r c d i)

private theorem ec59007_1512_1_3015 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_604 (ec59007_1512_1_2067 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_604 (ec59007_1512_1_495 p) (ec59007_1512_1_2067 p r c i) (ec59007_1512_1_2973 p r c d i)

private theorem ec59007_1512_1_3017 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) ec59007_1512_1_488 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_849 ec59007_1512_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2232 p r c d i ec59007_1512_1_79 ec59007_1512_1_488 (ec59007_1512_1_701 p) (ec59007_1512_1_2987 p r c d i)

private theorem ec59007_1512_1_3022 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_802 p r c d) (ec59007_1512_1_126 p (ec59007_1512_1_738 r c d)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1237 ec59007_1512_1_1717) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2568 p r c d i (ec59007_1512_1_2708 p r c d i)

private theorem ec59007_1512_1_3030 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_452 p c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_347) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_347 (ec59007_1512_1_452 p c) (ec59007_1512_1_1707 p) (ec59007_1512_1_3003 p c i)

private theorem ec59007_1512_1_3031 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_347 (ec59007_1512_1_1707 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_347 (ec59007_1512_1_452 p c) (ec59007_1512_1_1707 p) (ec59007_1512_1_3003 p c i)

private theorem ec59007_1512_1_3032 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_452 p c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_347) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_347 (ec59007_1512_1_452 p c) (ec59007_1512_1_1707 p) (ec59007_1512_1_3003 p c i)

private theorem ec59007_1512_1_3034 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_606 (ec59007_1512_1_2072 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_606 (ec59007_1512_1_495 p) (ec59007_1512_1_2072 p r c i) (ec59007_1512_1_2992 p r c d i)

private theorem ec59007_1512_1_3042 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec59007_1512_1_488) (Nat.mul (nat_lit 1) ec59007_1512_1_909) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2237 p r c d i ec59007_1512_1_488 ec59007_1512_1_909 (nat_lit 1) (ec59007_1512_1_3017 p r c d i)

private theorem ec59007_1512_1_3046 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_627 p) (ec59007_1512_1_99 p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1186 ec59007_1512_1_1063) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2569 p d i (ec59007_1512_1_2734 p d i)

private theorem ec59007_1512_1_3056 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_588 (ec59007_1512_1_2055 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_588 (ec59007_1512_1_543 p) (ec59007_1512_1_2055 p r c i) (ec59007_1512_1_3011 p r c d i)

private theorem ec59007_1512_1_3057 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_586 (ec59007_1512_1_2056 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_586 (ec59007_1512_1_501 p) (ec59007_1512_1_2056 p r c i) (ec59007_1512_1_3015 p r c d i)

private theorem ec59007_1512_1_3066 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) ec59007_1512_1_508 ec59007_1512_1_966 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_452 p c) ec59007_1512_1_508) (Nat.add ec59007_1512_1_1037 ec59007_1512_1_966) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2260 p c i (ec59007_1512_1_452 p c) ec59007_1512_1_508 ec59007_1512_1_1037 ec59007_1512_1_966 (ec59007_1512_1_3030 p c i)

private theorem ec59007_1512_1_3069 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_325 (ec59007_1512_1_1481 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_325 (ec59007_1512_1_822 p) (ec59007_1512_1_1481 p) (ec59007_1512_1_3031 p c i)

private theorem ec59007_1512_1_3070 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_126 p (ec59007_1512_1_196 c)) ec59007_1512_1_1640 → @Eq Real (ec59007_1512_1_452 p c) (ec59007_1512_1_126 p (ec59007_1512_1_196 c)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1032 ec59007_1512_1_1640) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2263 p c i (ec59007_1512_1_452 p c) (ec59007_1512_1_126 p (ec59007_1512_1_196 c)) ec59007_1512_1_1032 ec59007_1512_1_1640 (ec59007_1512_1_3032 p c i)

private theorem ec59007_1512_1_3071 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_83 p) (ec59007_1512_1_484 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1416 ec59007_1512_1_1350) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2565 p r c d i (ec59007_1512_1_2754 p r c d i)

private theorem ec59007_1512_1_3072 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_83 p) (ec59007_1512_1_185 d)) (Nat.add ec59007_1512_1_1243 ec59007_1512_1_963) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2478 p d i (ec59007_1512_1_2823 p d i)

private theorem ec59007_1512_1_3080 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_583 (ec59007_1512_1_2062 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_583 (ec59007_1512_1_501 p) (ec59007_1512_1_2062 p r c i) (ec59007_1512_1_3034 p r c d i)

private theorem ec59007_1512_1_3085 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_83 p) (ec59007_1512_1_484 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1415 ec59007_1512_1_1358) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2567 p r c d i (ec59007_1512_1_2762 p r c d i)

private theorem ec59007_1512_1_3091 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_247 (ec59007_1512_1_1269 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_247 (ec59007_1512_1_533 p) (ec59007_1512_1_1269 p) (ec59007_1512_1_3069 p c i)

private theorem ec59007_1512_1_3093 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_569 (ec59007_1512_1_2042 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_569 (ec59007_1512_1_99 p i) (ec59007_1512_1_2042 p r c) (ec59007_1512_1_3056 p r c d i)

private theorem ec59007_1512_1_3094 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_99 p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_938 ec59007_1512_1_569) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2297 p r c d i ec59007_1512_1_569 (ec59007_1512_1_99 p i) (ec59007_1512_1_2042 p r c) (ec59007_1512_1_3056 p r c d i)

private theorem ec59007_1512_1_3095 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (ec59007_1512_1_99 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_938 ec59007_1512_1_569) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2298 p r c d i ec59007_1512_1_569 (ec59007_1512_1_99 p i) (ec59007_1512_1_2042 p r c) (ec59007_1512_1_3056 p r c d i)

private theorem ec59007_1512_1_3100 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_570 (ec59007_1512_1_2035 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_570 (ec59007_1512_1_543 p) (ec59007_1512_1_2035 p r c i) (ec59007_1512_1_3057 p r c d i)

private theorem ec59007_1512_1_3105 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_161 p) (ec59007_1512_1_1076 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1204 ec59007_1512_1_1309) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2752 p c i (ec59007_1512_1_2592 p c i)

private theorem ec59007_1512_1_3106 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1204 ec59007_1512_1_1309) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3105 p c i (ec59007_1512_1_1155 p)

private theorem ec59007_1512_1_3113 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_564 (ec59007_1512_1_2044 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_564 (ec59007_1512_1_543 p) (ec59007_1512_1_2044 p r c i) (ec59007_1512_1_3080 p r c d i)

private theorem ec59007_1512_1_3120 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_157 (ec59007_1512_1_951 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_157 (ec59007_1512_1_574 p) (ec59007_1512_1_951 p) (ec59007_1512_1_3091 p c i)

private theorem ec59007_1512_1_3126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (ec59007_1512_1_802 p r c d) ec59007_1512_1_1408 → @LT.lt Real Real.instLT (ec59007_1512_1_99 p i) (ec59007_1512_1_802 p r c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add ec59007_1512_1_1188 ec59007_1512_1_1408) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2307 p r c d i (ec59007_1512_1_99 p i) (ec59007_1512_1_802 p r c d) ec59007_1512_1_1188 ec59007_1512_1_1408 (ec59007_1512_1_3094 p r c d i)

private theorem ec59007_1512_1_3129 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_538 (ec59007_1512_1_2010 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_538 (ec59007_1512_1_502 p) (ec59007_1512_1_2010 p r c) (ec59007_1512_1_3093 p r c d i)

private theorem ec59007_1512_1_3131 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_99 p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_942 ec59007_1512_1_544) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2314 p r c d i ec59007_1512_1_544 (ec59007_1512_1_99 p i) (ec59007_1512_1_2012 p r c) (ec59007_1512_1_3100 p r c d i)

private theorem ec59007_1512_1_3132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_544 (ec59007_1512_1_2012 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_544 (ec59007_1512_1_99 p i) (ec59007_1512_1_2012 p r c) (ec59007_1512_1_3100 p r c d i)

private theorem ec59007_1512_1_3133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (ec59007_1512_1_99 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 ec59007_1512_1_544) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i ec59007_1512_1_544 (ec59007_1512_1_99 p i) (ec59007_1512_1_2012 p r c) (ec59007_1512_1_3100 p r c d i)

private theorem ec59007_1512_1_3135 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1694) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1694 Bool.false (nat_lit 6553599) (ec59007_1512_1_3106 p c i)

private theorem ec59007_1512_1_3138 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) ec59007_1512_1_488 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_107 ec59007_1512_1_488 (ec59007_1512_1_690 p) (ec59007_1512_1_3120 p c i)

private theorem ec59007_1512_1_3139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_107 (ec59007_1512_1_690 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_107 ec59007_1512_1_488 (ec59007_1512_1_690 p) (ec59007_1512_1_3120 p c i)

private theorem ec59007_1512_1_3140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1512_1_488) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_107 ec59007_1512_1_488 (ec59007_1512_1_690 p) (ec59007_1512_1_3120 p c i)

private theorem ec59007_1512_1_3147 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_553 (ec59007_1512_1_2027 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_553 (ec59007_1512_1_99 p i) (ec59007_1512_1_2027 p r c) (ec59007_1512_1_3113 p r c d i)

private theorem ec59007_1512_1_3148 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_99 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_553) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_553 (ec59007_1512_1_99 p i) (ec59007_1512_1_2027 p r c) (ec59007_1512_1_3113 p r c d i)

private theorem ec59007_1512_1_3149 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_99 p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_936 ec59007_1512_1_553) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2329 p r c d i ec59007_1512_1_553 (ec59007_1512_1_99 p i) (ec59007_1512_1_2027 p r c) (ec59007_1512_1_3113 p r c d i)

private theorem ec59007_1512_1_3156 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_522 (ec59007_1512_1_1983 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_522 (ec59007_1512_1_547 p) (ec59007_1512_1_1983 p r c) (ec59007_1512_1_3129 p r c d i)

private theorem ec59007_1512_1_3159 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_802 p r c d) ec59007_1512_1_1405 → @LT.lt Real Real.instLT (ec59007_1512_1_99 p i) (ec59007_1512_1_802 p r c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1182 ec59007_1512_1_1405) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2316 p r c d i (ec59007_1512_1_99 p i) (ec59007_1512_1_802 p r c d) ec59007_1512_1_1182 ec59007_1512_1_1405 (ec59007_1512_1_3131 p r c d i)

private theorem ec59007_1512_1_3165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_10 ec59007_1512_1_311 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_10 (ec59007_1512_1_532 p) ec59007_1512_1_311 (ec59007_1512_1_3139 p c i)

private theorem ec59007_1512_1_3166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec59007_1512_1_488) (Nat.mul (nat_lit 2) ec59007_1512_1_941) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2267 p c i ec59007_1512_1_488 ec59007_1512_1_941 (nat_lit 2) (ec59007_1512_1_3138 p c i)

private theorem ec59007_1512_1_3167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_1512_1_488)) (Nat.mul (nat_lit 100) ec59007_1512_1_937) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2262 p c i ec59007_1512_1_488 ec59007_1512_1_937 (nat_lit 100) (ec59007_1512_1_3140 p c i)

private theorem ec59007_1512_1_3169 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_512 (ec59007_1512_1_1991 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_512 (ec59007_1512_1_502 p) (ec59007_1512_1_1991 p r c) (ec59007_1512_1_3132 p r c d i)

private theorem ec59007_1512_1_3176 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_946 p) (ec59007_1512_1_176 p))) (Nat.add ec59007_1512_1_1232 ec59007_1512_1_1244) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2721 p c i (ec59007_1512_1_2670 p c i)

private theorem ec59007_1512_1_3177 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_802 p r c d) ec59007_1512_1_1412 → @LT.lt Real Real.instLT (ec59007_1512_1_99 p i) (ec59007_1512_1_802 p r c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1183 ec59007_1512_1_1412) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2334 p r c d i (ec59007_1512_1_99 p i) (ec59007_1512_1_802 p r c d) ec59007_1512_1_1183 ec59007_1512_1_1412 (ec59007_1512_1_3149 p r c d i)

private theorem ec59007_1512_1_3178 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT (ec59007_1512_1_99 p i) (ec59007_1512_1_802 p r c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1045 ec59007_1512_1_1241) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2859 p r c d i (ec59007_1512_1_2546 p r c d i)

private theorem ec59007_1512_1_3179 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_946 p) (ec59007_1512_1_176 p))) (Nat.add ec59007_1512_1_1149 ec59007_1512_1_1158) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2719 p r c d i (ec59007_1512_1_2674 p r c d i)

private theorem ec59007_1512_1_3183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_518 (ec59007_1512_1_2004 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_518 (ec59007_1512_1_502 p) (ec59007_1512_1_2004 p r c) (ec59007_1512_1_3147 p r c d i)

private theorem ec59007_1512_1_3187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) ec59007_1512_1_133 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1169407678713443044964184332221820436480)) (ec59007_1512_1_3165 p c i)

private theorem ec59007_1512_1_3190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) ec59007_1512_1_186 ec59007_1512_1_920 → @LT.lt Real Real.instLT ec59007_1512_1_519 ec59007_1512_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_970 ec59007_1512_1_920) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2266 p c i ec59007_1512_1_519 ec59007_1512_1_186 ec59007_1512_1_970 ec59007_1512_1_920 (ec59007_1512_1_3167 p c i)

private theorem ec59007_1512_1_3192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_498 (ec59007_1512_1_1974 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_498 (ec59007_1512_1_139 r) (ec59007_1512_1_1974 p r c) (ec59007_1512_1_3156 p r c d i)

private theorem ec59007_1512_1_3193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_139 r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_938 ec59007_1512_1_498) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2297 p r c d i ec59007_1512_1_498 (ec59007_1512_1_139 r) (ec59007_1512_1_1974 p r c) (ec59007_1512_1_3156 p r c d i)

private theorem ec59007_1512_1_3198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_487 (ec59007_1512_1_1966 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_487 (ec59007_1512_1_547 p) (ec59007_1512_1_1966 p r c) (ec59007_1512_1_3169 p r c d i)

private theorem ec59007_1512_1_3202 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec59007_1512_1_133) (Nat.mul (nat_lit 70) ec59007_1512_1_908) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2274 p c i (nat_lit 70) (ec59007_1512_1_3187 p c i)

private theorem ec59007_1512_1_3205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_1076 p) ec59007_1512_1_1219 → @Eq Real (ec59007_1512_1_1076 p) (ec59007_1512_1_1040 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1681 ec59007_1512_1_1219) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2265 p c i (ec59007_1512_1_1040 p) (ec59007_1512_1_1076 p) ec59007_1512_1_1681 ec59007_1512_1_1219 (ec59007_1512_1_3176 p c i)

private theorem ec59007_1512_1_3206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (ec59007_1512_1_1076 p) ec59007_1512_1_1136 → @Eq Real (ec59007_1512_1_1076 p) (ec59007_1512_1_1040 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1601 ec59007_1512_1_1136) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2243 p r c d i (ec59007_1512_1_1040 p) (ec59007_1512_1_1076 p) ec59007_1512_1_1601 ec59007_1512_1_1136 (ec59007_1512_1_3179 p r c d i)

private theorem ec59007_1512_1_3212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_496 (ec59007_1512_1_1978 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_496 (ec59007_1512_1_547 p) (ec59007_1512_1_1978 p r c) (ec59007_1512_1_3183 p r c d i)

private theorem ec59007_1512_1_3213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1512_1_139 r))) (Nat.mul (nat_lit 2) ec59007_1512_1_1152) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2304 p r c d i (ec59007_1512_1_139 r) ec59007_1512_1_1152 (nat_lit 2) (ec59007_1512_1_3193 p r c d i)

private theorem ec59007_1512_1_3215 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (ec59007_1512_1_479 r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_938 ec59007_1512_1_461) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2298 p r c d i ec59007_1512_1_461 (ec59007_1512_1_479 r) (ec59007_1512_1_1941 p r c) (ec59007_1512_1_3192 p r c d i)

private theorem ec59007_1512_1_3216 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_461 (ec59007_1512_1_1941 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_461 (ec59007_1512_1_479 r) (ec59007_1512_1_1941 p r c) (ec59007_1512_1_3192 p r c d i)

private theorem ec59007_1512_1_3219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_464 (ec59007_1512_1_1944 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_464 (ec59007_1512_1_200 r) (ec59007_1512_1_1944 p r c) (ec59007_1512_1_3198 p r c d i)

private theorem ec59007_1512_1_3220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (ec59007_1512_1_200 r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 ec59007_1512_1_464) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i ec59007_1512_1_464 (ec59007_1512_1_200 r) (ec59007_1512_1_1944 p r c) (ec59007_1512_1_3198 p r c d i)

private theorem ec59007_1512_1_3221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_133 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add (nat_lit 0) ec59007_1512_1_908) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2266 p c i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_133 (nat_lit 0) ec59007_1512_1_908 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1512_1_2258 p c i)) (ec59007_1512_1_3187 p c i)

private theorem ec59007_1512_1_3222 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add (nat_lit 0) ec59007_1512_1_908) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3221 p c i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec59007_1512_1_3229 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_467 (ec59007_1512_1_1928 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_467 (ec59007_1512_1_822 p) (ec59007_1512_1_1928 p r c) (ec59007_1512_1_3212 p r c d i)

private theorem ec59007_1512_1_3234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) ec59007_1512_1_511 ec59007_1512_1_1025 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_479 r) ec59007_1512_1_511) (Nat.add ec59007_1512_1_1129 ec59007_1512_1_1025) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2306 p r c d i (ec59007_1512_1_479 r) ec59007_1512_1_511 ec59007_1512_1_1129 ec59007_1512_1_1025 (ec59007_1512_1_3215 p r c d i)

private theorem ec59007_1512_1_3235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 292351919678360761193473852684028346367)) ec59007_1512_1_930) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_930 Bool.true (nat_lit 292351919678360761193473852684028346367) (ec59007_1512_1_3222 p c i)

private theorem ec59007_1512_1_3237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_433 (ec59007_1512_1_1877 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_433 (ec59007_1512_1_822 p) (ec59007_1512_1_1877 p r c) (ec59007_1512_1_3216 p r c d i)

private theorem ec59007_1512_1_3239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) ec59007_1512_1_511 ec59007_1512_1_1021 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_200 r) ec59007_1512_1_511) (Nat.add ec59007_1512_1_1131 ec59007_1512_1_1021) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2320 p r c d i (ec59007_1512_1_200 r) ec59007_1512_1_511 ec59007_1512_1_1131 ec59007_1512_1_1021 (ec59007_1512_1_3220 p r c d i)

private theorem ec59007_1512_1_3243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_479 r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_942 ec59007_1512_1_447) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2314 p r c d i ec59007_1512_1_447 (ec59007_1512_1_479 r) (ec59007_1512_1_1920 p r c) (ec59007_1512_1_3219 p r c d i)

private theorem ec59007_1512_1_3244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (ec59007_1512_1_479 r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 ec59007_1512_1_447) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i ec59007_1512_1_447 (ec59007_1512_1_479 r) (ec59007_1512_1_1920 p r c) (ec59007_1512_1_3219 p r c d i)

private theorem ec59007_1512_1_3245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_447 (ec59007_1512_1_1920 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_447 (ec59007_1512_1_479 r) (ec59007_1512_1_1920 p r c) (ec59007_1512_1_3219 p r c d i)

private theorem ec59007_1512_1_3251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_493 p) (ec59007_1512_1_176 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1177 ec59007_1512_1_1245) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2798 p c i (ec59007_1512_1_2672 p c i)

private theorem ec59007_1512_1_3252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_83 p) (ec59007_1512_1_196 c)) (Nat.add ec59007_1512_1_1357 ec59007_1512_1_1059) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2509 p c i (ec59007_1512_1_3001 p c i)

private theorem ec59007_1512_1_3253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1177 ec59007_1512_1_1245) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3251 p c i (ec59007_1512_1_1535 p)

private theorem ec59007_1512_1_3258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) ec59007_1512_1_1479 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_950 ec59007_1512_1_1479) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i ec59007_1512_1_950 ec59007_1512_1_1479 Bool.true Bool.true (ec59007_1512_1_3235 p c i)

private theorem ec59007_1512_1_3261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_620 r c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_446) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_446 (ec59007_1512_1_620 r c) (ec59007_1512_1_1874 p r c) (ec59007_1512_1_3229 p r c d i)

private theorem ec59007_1512_1_3262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_446 (ec59007_1512_1_1874 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_446 (ec59007_1512_1_620 r c) (ec59007_1512_1_1874 p r c) (ec59007_1512_1_3229 p r c d i)

private theorem ec59007_1512_1_3264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_627 p) (ec59007_1512_1_99 p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1185 ec59007_1512_1_1056) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2644 p r c d i (ec59007_1512_1_2836 p r c d i)

private theorem ec59007_1512_1_3267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_620 r c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_938 ec59007_1512_1_406) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2297 p r c d i ec59007_1512_1_406 (ec59007_1512_1_620 r c) (ec59007_1512_1_1792 p r c) (ec59007_1512_1_3237 p r c d i)

private theorem ec59007_1512_1_3268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_406 (ec59007_1512_1_1792 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_406 (ec59007_1512_1_620 r c) (ec59007_1512_1_1792 p r c) (ec59007_1512_1_3237 p r c d i)

private theorem ec59007_1512_1_3269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (ec59007_1512_1_620 r c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_938 ec59007_1512_1_406) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2298 p r c d i ec59007_1512_1_406 (ec59007_1512_1_620 r c) (ec59007_1512_1_1792 p r c) (ec59007_1512_1_3237 p r c d i)

private theorem ec59007_1512_1_3272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) ec59007_1512_1_511 ec59007_1512_1_1021 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_479 r) ec59007_1512_1_511) (Nat.add ec59007_1512_1_1116 ec59007_1512_1_1021) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2320 p r c d i (ec59007_1512_1_479 r) ec59007_1512_1_511 ec59007_1512_1_1116 ec59007_1512_1_1021 (ec59007_1512_1_3244 p r c d i)

private theorem ec59007_1512_1_3274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_200 r) ec59007_1512_1_511) ec59007_1512_1_1552 → @LE.le Real Real.instLE (ec59007_1512_1_479 r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_200 r) ec59007_1512_1_511) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1120 ec59007_1512_1_1552) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2319 p r c d i (ec59007_1512_1_479 r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_200 r) ec59007_1512_1_511) ec59007_1512_1_1120 ec59007_1512_1_1552 (ec59007_1512_1_3243 p r c d i)

private theorem ec59007_1512_1_3277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_408 (ec59007_1512_1_1826 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_408 (ec59007_1512_1_822 p) (ec59007_1512_1_1826 p r c) (ec59007_1512_1_3245 p r c d i)

private theorem ec59007_1512_1_3284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1656) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1656 Bool.false (nat_lit 6553599) (ec59007_1512_1_3253 p c i)

private theorem ec59007_1512_1_3292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_405 (ec59007_1512_1_1746 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_405 (ec59007_1512_1_721 p r c) (ec59007_1512_1_1746 p r c) (ec59007_1512_1_3262 p r c d i)

private theorem ec59007_1512_1_3293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_721 p r c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_936 ec59007_1512_1_405) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2329 p r c d i ec59007_1512_1_405 (ec59007_1512_1_721 p r c) (ec59007_1512_1_1746 p r c) (ec59007_1512_1_3262 p r c d i)

private theorem ec59007_1512_1_3294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_721 p r c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_405) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_405 (ec59007_1512_1_721 p r c) (ec59007_1512_1_1746 p r c) (ec59007_1512_1_3262 p r c d i)

private theorem ec59007_1512_1_3296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_378 (ec59007_1512_1_1570 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_378 (ec59007_1512_1_721 p r c) (ec59007_1512_1_1570 p r) (ec59007_1512_1_3268 p r c d i)

private theorem ec59007_1512_1_3297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_721 p r c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_938 ec59007_1512_1_378) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2297 p r c d i ec59007_1512_1_378 (ec59007_1512_1_721 p r c) (ec59007_1512_1_1570 p r) (ec59007_1512_1_3268 p r c d i)

private theorem ec59007_1512_1_3298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (ec59007_1512_1_721 p r c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_938 ec59007_1512_1_378) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2298 p r c d i ec59007_1512_1_378 (ec59007_1512_1_721 p r c) (ec59007_1512_1_1570 p r) (ec59007_1512_1_3268 p r c d i)

private theorem ec59007_1512_1_3299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (ec59007_1512_1_737 r) ec59007_1512_1_1547 → @LE.le Real Real.instLE (ec59007_1512_1_620 r c) (ec59007_1512_1_737 r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add ec59007_1512_1_1109 ec59007_1512_1_1547) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2300 p r c d i (ec59007_1512_1_620 r c) (ec59007_1512_1_737 r) ec59007_1512_1_1109 ec59007_1512_1_1547 (ec59007_1512_1_3267 p r c d i)

private theorem ec59007_1512_1_3304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_370 (ec59007_1512_1_1650 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_370 (ec59007_1512_1_620 r c) (ec59007_1512_1_1650 p r c) (ec59007_1512_1_3277 p r c d i)

private theorem ec59007_1512_1_3305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_620 r c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_942 ec59007_1512_1_370) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2314 p r c d i ec59007_1512_1_370 (ec59007_1512_1_620 r c) (ec59007_1512_1_1650 p r c) (ec59007_1512_1_3277 p r c d i)

private theorem ec59007_1512_1_3306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (ec59007_1512_1_620 r c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 ec59007_1512_1_370) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i ec59007_1512_1_370 (ec59007_1512_1_620 r c) (ec59007_1512_1_1650 p r c) (ec59007_1512_1_3277 p r c d i)

private theorem ec59007_1512_1_3310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) ec59007_1512_1_1906 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1672 ec59007_1512_1_1906) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i ec59007_1512_1_1672 ec59007_1512_1_1906 Bool.false Bool.false (ec59007_1512_1_3284 p c i)

private theorem ec59007_1512_1_3316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_380 (ec59007_1512_1_1580 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_380 (ec59007_1512_1_533 p) (ec59007_1512_1_1580 p r c) (ec59007_1512_1_3292 p r c d i)

private theorem ec59007_1512_1_3319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) ec59007_1512_1_511 ec59007_1512_1_1030 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_721 p r c) ec59007_1512_1_511) (Nat.add ec59007_1512_1_1108 ec59007_1512_1_1030) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2338 p r c d i (ec59007_1512_1_721 p r c) ec59007_1512_1_511 ec59007_1512_1_1108 ec59007_1512_1_1030 (ec59007_1512_1_3294 p r c d i)

private theorem ec59007_1512_1_3321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_318 (ec59007_1512_1_1462 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_318 (ec59007_1512_1_533 p) (ec59007_1512_1_1462 p r) (ec59007_1512_1_3296 p r c d i)

private theorem ec59007_1512_1_3324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_677 p r c) ec59007_1512_1_1727 → @Eq Real (ec59007_1512_1_721 p r c) (ec59007_1512_1_677 p r c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1103 ec59007_1512_1_1727) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2331 p r c d i (ec59007_1512_1_721 p r c) (ec59007_1512_1_677 p r c) ec59007_1512_1_1103 ec59007_1512_1_1727 (ec59007_1512_1_3293 p r c d i)

private theorem ec59007_1512_1_3325 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) ec59007_1512_1_511 ec59007_1512_1_1025 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_721 p r c) ec59007_1512_1_511) (Nat.add ec59007_1512_1_1084 ec59007_1512_1_1025) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2306 p r c d i (ec59007_1512_1_721 p r c) ec59007_1512_1_511 ec59007_1512_1_1084 ec59007_1512_1_1025 (ec59007_1512_1_3298 p r c d i)

private theorem ec59007_1512_1_3327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (ec59007_1512_1_677 p r c) ec59007_1512_1_1712 → @Eq Real (ec59007_1512_1_721 p r c) (ec59007_1512_1_677 p r c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add ec59007_1512_1_1092 ec59007_1512_1_1712) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2308 p r c d i (ec59007_1512_1_721 p r c) (ec59007_1512_1_677 p r c) ec59007_1512_1_1092 ec59007_1512_1_1712 (ec59007_1512_1_3297 p r c d i)

private theorem ec59007_1512_1_3328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_627 p) (ec59007_1512_1_99 p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1292 ec59007_1512_1_1104) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2634 p c i (ec59007_1512_1_2914 p c i)

private theorem ec59007_1512_1_3329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_319 (ec59007_1512_1_1483 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_319 (ec59007_1512_1_721 p r c) (ec59007_1512_1_1483 p) (ec59007_1512_1_3304 p r c d i)

private theorem ec59007_1512_1_3330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_721 p r c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_942 ec59007_1512_1_319) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2314 p r c d i ec59007_1512_1_319 (ec59007_1512_1_721 p r c) (ec59007_1512_1_1483 p) (ec59007_1512_1_3304 p r c d i)

private theorem ec59007_1512_1_3331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (ec59007_1512_1_721 p r c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 ec59007_1512_1_319) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i ec59007_1512_1_319 (ec59007_1512_1_721 p r c) (ec59007_1512_1_1483 p) (ec59007_1512_1_3304 p r c d i)

private theorem ec59007_1512_1_3332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_737 r) ec59007_1512_1_1540 → @LE.le Real Real.instLE (ec59007_1512_1_620 r c) (ec59007_1512_1_737 r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1095 ec59007_1512_1_1540) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2319 p r c d i (ec59007_1512_1_620 r c) (ec59007_1512_1_737 r) ec59007_1512_1_1095 ec59007_1512_1_1540 (ec59007_1512_1_3305 p r c d i)

private theorem ec59007_1512_1_3339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_451 r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_936 ec59007_1512_1_308) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2329 p r c d i ec59007_1512_1_308 (ec59007_1512_1_451 r) (ec59007_1512_1_1489 p r c) (ec59007_1512_1_3316 p r c d i)

private theorem ec59007_1512_1_3340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_451 r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_308) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_308 (ec59007_1512_1_451 r) (ec59007_1512_1_1489 p r c) (ec59007_1512_1_3316 p r c d i)

private theorem ec59007_1512_1_3341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_308 (ec59007_1512_1_1489 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_308 (ec59007_1512_1_451 r) (ec59007_1512_1_1489 p r c) (ec59007_1512_1_3316 p r c d i)

private theorem ec59007_1512_1_3343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_215 (ec59007_1512_1_1267 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_215 (ec59007_1512_1_451 r) (ec59007_1512_1_1267 p) (ec59007_1512_1_3321 p r c d i)

private theorem ec59007_1512_1_3344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (ec59007_1512_1_451 r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_938 ec59007_1512_1_215) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2298 p r c d i ec59007_1512_1_215 (ec59007_1512_1_451 r) (ec59007_1512_1_1267 p) (ec59007_1512_1_3321 p r c d i)

private theorem ec59007_1512_1_3351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_946 p) (ec59007_1512_1_176 p))) (Nat.add ec59007_1512_1_1335 ec59007_1512_1_1355) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2806 p r c d i (ec59007_1512_1_2750 p r c d i)

private theorem ec59007_1512_1_3353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_219 (ec59007_1512_1_1279 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_219 (ec59007_1512_1_533 p) (ec59007_1512_1_1279 p) (ec59007_1512_1_3329 p r c d i)

private theorem ec59007_1512_1_3355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) ec59007_1512_1_511 ec59007_1512_1_1021 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_721 p r c) ec59007_1512_1_511) (Nat.add ec59007_1512_1_1066 ec59007_1512_1_1021) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2320 p r c d i (ec59007_1512_1_721 p r c) ec59007_1512_1_511 ec59007_1512_1_1066 ec59007_1512_1_1021 (ec59007_1512_1_3331 p r c d i)

private theorem ec59007_1512_1_3356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_677 p r c) ec59007_1512_1_1700 → @Eq Real (ec59007_1512_1_721 p r c) (ec59007_1512_1_677 p r c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1070 ec59007_1512_1_1700) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2322 p r c d i (ec59007_1512_1_721 p r c) (ec59007_1512_1_677 p r c) ec59007_1512_1_1070 ec59007_1512_1_1700 (ec59007_1512_1_3330 p r c d i)

private theorem ec59007_1512_1_3370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1512_1_451 r))) (Nat.mul (nat_lit 2) ec59007_1512_1_1074) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2336 p r c d i (ec59007_1512_1_451 r) ec59007_1512_1_1074 (nat_lit 2) (ec59007_1512_1_3339 p r c d i)

private theorem ec59007_1512_1_3371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec59007_1512_1_451 r)) (Nat.mul (nat_lit 4) ec59007_1512_1_1068) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2333 p r c d i (ec59007_1512_1_451 r) ec59007_1512_1_1068 (nat_lit 4) (ec59007_1512_1_3340 p r c d i)

private theorem ec59007_1512_1_3372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) ec59007_1512_1_183 (ec59007_1512_1_948 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2295 p r c d i ec59007_1512_1_183 (ec59007_1512_1_574 p) (ec59007_1512_1_948 p) (ec59007_1512_1_3343 p r c d i)

private theorem ec59007_1512_1_3376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_262 (ec59007_1512_1_1311 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_262 (ec59007_1512_1_574 p) (ec59007_1512_1_1311 p r c) (ec59007_1512_1_3341 p r c d i)

private theorem ec59007_1512_1_3385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_162 (ec59007_1512_1_953 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_162 (ec59007_1512_1_574 p) (ec59007_1512_1_953 p) (ec59007_1512_1_3353 p r c d i)

private theorem ec59007_1512_1_3389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (ec59007_1512_1_1076 p) ec59007_1512_1_1325 → @Eq Real (ec59007_1512_1_1076 p) (ec59007_1512_1_1040 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add ec59007_1512_1_1782 ec59007_1512_1_1325) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2302 p r c d i (ec59007_1512_1_1040 p) (ec59007_1512_1_1076 p) ec59007_1512_1_1782 ec59007_1512_1_1325 (ec59007_1512_1_3351 p r c d i)

private theorem ec59007_1512_1_3397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_1076 p) (ec59007_1512_1_1040 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1603 ec59007_1512_1_1133) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2993 p d i (ec59007_1512_1_2643 p d i)

private theorem ec59007_1512_1_3399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) ec59007_1512_1_488 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_938 ec59007_1512_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2298 p r c d i ec59007_1512_1_105 ec59007_1512_1_488 (ec59007_1512_1_702 p) (ec59007_1512_1_3372 p r c d i)

private theorem ec59007_1512_1_3401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) ec59007_1512_1_171 (ec59007_1512_1_949 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2325 p r c d i ec59007_1512_1_171 (ec59007_1512_1_602 r c) (ec59007_1512_1_949 p) (ec59007_1512_1_3376 p r c d i)

private theorem ec59007_1512_1_3402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (ec59007_1512_1_602 r c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_171) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_171 (ec59007_1512_1_602 r c) (ec59007_1512_1_949 p) (ec59007_1512_1_3376 p r c d i)

private theorem ec59007_1512_1_3403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_602 r c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_936 ec59007_1512_1_171) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2329 p r c d i ec59007_1512_1_171 (ec59007_1512_1_602 r c) (ec59007_1512_1_949 p) (ec59007_1512_1_3376 p r c d i)

private theorem ec59007_1512_1_3405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_51 p) (ec59007_1512_1_495 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1142 ec59007_1512_1_1193) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2849 p c i (ec59007_1512_1_2759 p c i)

private theorem ec59007_1512_1_3406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1142 ec59007_1512_1_1193) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3405 p c i (ec59007_1512_1_575 p)

private theorem ec59007_1512_1_3407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) ec59007_1512_1_488 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 ec59007_1512_1_112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i ec59007_1512_1_112 ec59007_1512_1_488 (ec59007_1512_1_698 p) (ec59007_1512_1_3385 p r c d i)

private theorem ec59007_1512_1_3416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT (ec59007_1512_1_99 p i) (ec59007_1512_1_802 p r c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add ec59007_1512_1_1188 ec59007_1512_1_1408) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3126 p r c d i (ec59007_1512_1_2572 p r c d i)

private theorem ec59007_1512_1_3423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_1512_1_1615) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1615 Bool.false (nat_lit 19660799) (ec59007_1512_1_3406 p c i)

private theorem ec59007_1512_1_3425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec59007_1512_1_488) (Nat.mul (nat_lit 1) ec59007_1512_1_1006) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2305 p r c d i ec59007_1512_1_488 ec59007_1512_1_1006 (nat_lit 1) (ec59007_1512_1_3399 p r c d i)

private theorem ec59007_1512_1_3426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) ec59007_1512_1_488 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_936 ec59007_1512_1_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2326 p r c d i ec59007_1512_1_104 ec59007_1512_1_488 (ec59007_1512_1_696 p) (ec59007_1512_1_3401 p r c d i)

private theorem ec59007_1512_1_3429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec59007_1512_1_602 r c))) (Nat.mul (nat_lit 4) ec59007_1512_1_1024) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2336 p r c d i (ec59007_1512_1_602 r c) ec59007_1512_1_1024 (nat_lit 4) (ec59007_1512_1_3403 p r c d i)

private theorem ec59007_1512_1_3430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec59007_1512_1_602 r c)) (Nat.mul (nat_lit 4) ec59007_1512_1_1020) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2333 p r c d i (ec59007_1512_1_602 r c) ec59007_1512_1_1020 (nat_lit 4) (ec59007_1512_1_3402 p r c d i)

private theorem ec59007_1512_1_3438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec59007_1512_1_488) (Nat.mul (nat_lit 1) ec59007_1512_1_999) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2318 p r c d i ec59007_1512_1_488 ec59007_1512_1_999 (nat_lit 1) (ec59007_1512_1_3407 p r c d i)

private theorem ec59007_1512_1_3444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1603 ec59007_1512_1_1133) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3397 p d i (ec59007_1512_1_2366 p)

private theorem ec59007_1512_1_3447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) ec59007_1512_1_1710 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1625 ec59007_1512_1_1710) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i ec59007_1512_1_1625 ec59007_1512_1_1710 Bool.false Bool.false (ec59007_1512_1_3423 p c i)

private theorem ec59007_1512_1_3456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec59007_1512_1_488) (Nat.mul (nat_lit 1) ec59007_1512_1_998) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2333 p r c d i ec59007_1512_1_488 ec59007_1512_1_998 (nat_lit 1) (ec59007_1512_1_3426 p r c d i)

private theorem ec59007_1512_1_3458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT (ec59007_1512_1_99 p i) (ec59007_1512_1_802 p r c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1182 ec59007_1512_1_1405) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3159 p r c d i (ec59007_1512_1_2574 p r c d i)

private theorem ec59007_1512_1_3463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (ec59007_1512_1_905 r c d) ec59007_1512_1_1688 → @LT.lt Real Real.instLT (ec59007_1512_1_621 r c) (ec59007_1512_1_905 r c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1053 ec59007_1512_1_1688) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2334 p r c d i (ec59007_1512_1_621 r c) (ec59007_1512_1_905 r c d) ec59007_1512_1_1053 ec59007_1512_1_1688 (ec59007_1512_1_3429 p r c d i)

private theorem ec59007_1512_1_3471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1865) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2212 p d i ec59007_1512_1_1865 Bool.false (nat_lit 6553599) (ec59007_1512_1_3444 p d i)

private theorem ec59007_1512_1_3472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1512_1_139 r))) (Nat.mul (nat_lit 2) ec59007_1512_1_1152) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (Nat.add (Nat.add ec59007_1512_1_2362 ec59007_1512_1_2374) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec59007_1512_1_1152) ec59007_1512_1_1051)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (Nat.add ec59007_1512_1_2362 ec59007_1512_1_2374) s → @LE.le Real Real.instLE (ec59007_1512_1_451 r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1512_1_139 r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i) (Nat.add ec59007_1512_1_2362 ec59007_1512_1_2374) (ec59007_1512_1_451 r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1512_1_139 r)) ec59007_1512_1_1051 (Nat.mul (nat_lit 2) ec59007_1512_1_1152) (ec59007_1512_1_3344 p r c d i)

private theorem ec59007_1512_1_3481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT (ec59007_1512_1_99 p i) (ec59007_1512_1_802 p r c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1183 ec59007_1512_1_1412) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3177 p r c d i (ec59007_1512_1_2585 p r c d i)

private theorem ec59007_1512_1_3495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) ec59007_1512_1_1960 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1871 ec59007_1512_1_1960) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2211 p d i ec59007_1512_1_1871 ec59007_1512_1_1960 Bool.false Bool.false (ec59007_1512_1_3471 p d i)

private theorem ec59007_1512_1_3512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1512_1_451 r))) (Nat.mul (nat_lit 2) ec59007_1512_1_1074) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (Nat.add (Nat.add ec59007_1512_1_2361 ec59007_1512_1_2375) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec59007_1512_1_1074) ec59007_1512_1_1020)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (Nat.add ec59007_1512_1_2361 ec59007_1512_1_2375) s → @LE.le Real Real.instLE (ec59007_1512_1_602 r c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1512_1_451 r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i) (Nat.add ec59007_1512_1_2361 ec59007_1512_1_2375) (ec59007_1512_1_602 r c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1512_1_451 r)) ec59007_1512_1_1020 (Nat.mul (nat_lit 2) ec59007_1512_1_1074) (ec59007_1512_1_3402 p r c d i)

private theorem ec59007_1512_1_3528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_627 p) (ec59007_1512_1_99 p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add ec59007_1512_1_1381 ec59007_1512_1_1197) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2701 p r c d i (ec59007_1512_1_3095 p r c d i)

private theorem ec59007_1512_1_3536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_83 p) (ec59007_1512_1_620 r c)) (Nat.add ec59007_1512_1_1417 ec59007_1512_1_1110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2559 p r c d i (ec59007_1512_1_3269 p r c d i)

private theorem ec59007_1512_1_3538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_83 p) (ec59007_1512_1_620 r c)) (Nat.add ec59007_1512_1_1414 ec59007_1512_1_1117) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2566 p r c d i (ec59007_1512_1_3261 p r c d i)

private theorem ec59007_1512_1_3549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_543 p) (ec59007_1512_1_501 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1137 ec59007_1512_1_1112) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2876 p c i (ec59007_1512_1_2878 p c i)

private theorem ec59007_1512_1_3550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1137 ec59007_1512_1_1112) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3549 p c i (ec59007_1512_1_523 p)

private theorem ec59007_1512_1_3568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_83 p) (ec59007_1512_1_620 r c)) (Nat.add ec59007_1512_1_1413 ec59007_1512_1_1082) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2561 p r c d i (ec59007_1512_1_3306 p r c d i)

private theorem ec59007_1512_1_3570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 24182783999)) ec59007_1512_1_1577) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1577 Bool.false (nat_lit 24182783999) (ec59007_1512_1_3550 p c i)

private theorem ec59007_1512_1_3572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2201 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_453 p d) ec59007_1512_1_508) (Nat.add ec59007_1512_1_944 ec59007_1512_1_899) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2867 p d i (ec59007_1512_1_2932 p d i)

private theorem ec59007_1512_1_3592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_627 p) (ec59007_1512_1_99 p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1364 ec59007_1512_1_1175) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2738 p r c d i (ec59007_1512_1_3133 p r c d i)

private theorem ec59007_1512_1_3604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_627 p) (ec59007_1512_1_99 p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1366 ec59007_1512_1_1180) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2751 p r c d i (ec59007_1512_1_3148 p r c d i)

private theorem ec59007_1512_1_3614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_1076 p) (ec59007_1512_1_1040 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1601 ec59007_1512_1_1136) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3206 p r c d i (ec59007_1512_1_2726 p r c d i)

private theorem ec59007_1512_1_3615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_1076 p) (ec59007_1512_1_1040 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1681 ec59007_1512_1_1219) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3205 p c i (ec59007_1512_1_2732 p c i)

private theorem ec59007_1512_1_3625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_453 p d) (ec59007_1512_1_126 p (ec59007_1512_1_185 d)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_939 ec59007_1512_1_1571) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2872 p d i (ec59007_1512_1_3072 p d i)

private theorem ec59007_1512_1_3630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_547 p) (ec59007_1512_1_502 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1093 ec59007_1512_1_1069) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2972 p c i (ec59007_1512_1_2976 p c i)

private theorem ec59007_1512_1_3631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1093 ec59007_1512_1_1069) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3630 p c i (ec59007_1512_1_525 p)

private theorem ec59007_1512_1_3634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1601 ec59007_1512_1_1136) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3614 p r c d i (ec59007_1512_1_2366 p)

private theorem ec59007_1512_1_3635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1681 ec59007_1512_1_1219) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3615 p c i (ec59007_1512_1_2366 p)

private theorem ec59007_1512_1_3643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 15848429322279321599)) ec59007_1512_1_1539) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1539 Bool.false (nat_lit 15848429322279321599) (ec59007_1512_1_3631 p c i)

private theorem ec59007_1512_1_3650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1866) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2236 p r c d i ec59007_1512_1_1866 Bool.false (nat_lit 6553599) (ec59007_1512_1_3634 p r c d i)

private theorem ec59007_1512_1_3651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1902) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1902 Bool.false (nat_lit 6553599) (ec59007_1512_1_3635 p c i)

private theorem ec59007_1512_1_3652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_725 r c d) (ec59007_1512_1_480 r)) (Nat.add ec59007_1512_1_1395 ec59007_1512_1_1091) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2636 p r c d i (ec59007_1512_1_3371 p r c d i)

private theorem ec59007_1512_1_3656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) ec59007_1512_1_1582 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1554 ec59007_1512_1_1582) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i ec59007_1512_1_1554 ec59007_1512_1_1582 Bool.false Bool.false (ec59007_1512_1_3643 p c i)

private theorem ec59007_1512_1_3657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2233 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_185 d) ec59007_1512_1_511) (Nat.add ec59007_1512_1_962 ec59007_1512_1_924) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2965 p r c d i (ec59007_1512_1_3042 p r c d i)

private theorem ec59007_1512_1_3663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) ec59007_1512_1_2038 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add ec59007_1512_1_1872 ec59007_1512_1_2038) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2244 p r c d i ec59007_1512_1_1872 ec59007_1512_1_2038 Bool.false Bool.false (ec59007_1512_1_3650 p r c d i)

private theorem ec59007_1512_1_3684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT (ec59007_1512_1_741 r c d) (ec59007_1512_1_621 r c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1407 ec59007_1512_1_1058) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2662 p r c d i (ec59007_1512_1_3430 p r c d i)

private theorem ec59007_1512_1_3690 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_738 r c d)) (ec59007_1512_1_855 ec59007_1512_1_761) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (Nat.add (Nat.add ec59007_1512_1_2351 ec59007_1512_1_2360) (Nat.mul (Nat.succ n) (Nat.add (ec59007_1512_1_855 ec59007_1512_1_761) (Nat.add ec59007_1512_1_962 ec59007_1512_1_924))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (Nat.add ec59007_1512_1_2351 ec59007_1512_1_2360) Bool.true → @LT.lt Real Real.instLT (ec59007_1512_1_617 d) (ec59007_1512_1_738 r c d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i) (Nat.add ec59007_1512_1_2351 ec59007_1512_1_2360) (ec59007_1512_1_617 d) (ec59007_1512_1_738 r c d) (Nat.add ec59007_1512_1_962 ec59007_1512_1_924) (ec59007_1512_1_855 ec59007_1512_1_761) (ec59007_1512_1_3657 p r c d i)

private theorem ec59007_1512_1_3726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_452 p c) ec59007_1512_1_508) (Nat.add ec59007_1512_1_1037 ec59007_1512_1_966) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3066 p c i (ec59007_1512_1_3166 p c i)

private theorem ec59007_1512_1_3731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_1076 p) (ec59007_1512_1_1040 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add ec59007_1512_1_1782 ec59007_1512_1_1325) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3389 p r c d i (ec59007_1512_1_2815 p r c d i)

private theorem ec59007_1512_1_3741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add ec59007_1512_1_1782 ec59007_1512_1_1325) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3731 p r c d i (ec59007_1512_1_2366 p)

private theorem ec59007_1512_1_3750 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1934) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2299 p r c d i ec59007_1512_1_1934 Bool.false (nat_lit 6553599) (ec59007_1512_1_3741 p r c d i)

private theorem ec59007_1512_1_3751 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_452 p c) (ec59007_1512_1_126 p (ec59007_1512_1_196 c)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1032 ec59007_1512_1_1640) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3070 p c i (ec59007_1512_1_3252 p c i)

private theorem ec59007_1512_1_3753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (Nat.add (Nat.add ec59007_1512_1_2351 ec59007_1512_1_2360) (Nat.mul (Nat.succ n) (Nat.add (ec59007_1512_1_855 ec59007_1512_1_761) (Nat.add ec59007_1512_1_962 ec59007_1512_1_924))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (Nat.add ec59007_1512_1_2351 ec59007_1512_1_2360) Bool.true → @LT.lt Real Real.instLT (ec59007_1512_1_617 d) (ec59007_1512_1_738 r c d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3690 p r c d i (ec59007_1512_1_2477 p r c d i)

private theorem ec59007_1512_1_3754 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (Nat.add (Nat.add ec59007_1512_1_2351 ec59007_1512_1_2360) (Nat.mul (Nat.succ (nat_lit 6553599)) (Nat.add (ec59007_1512_1_855 ec59007_1512_1_761) (Nat.add ec59007_1512_1_962 ec59007_1512_1_924))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (Nat.add ec59007_1512_1_2351 ec59007_1512_1_2360) Bool.true → @LT.lt Real Real.instLT (ec59007_1512_1_617 d) (ec59007_1512_1_738 r c d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3753 p r c d i (nat_lit 6553599)

private theorem ec59007_1512_1_3755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_849 (ec59007_1512_1_2222 p r c d i)) (Nat.add ec59007_1512_1_2351 ec59007_1512_1_2360) Bool.true → @LT.lt Real Real.instLT (ec59007_1512_1_617 d) (ec59007_1512_1_738 r c d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3754 p r c d i ((by decide +kernel))

private theorem ec59007_1512_1_3756 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) ec59007_1512_1_1837 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add ec59007_1512_1_1935 ec59007_1512_1_1837) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2303 p r c d i ec59007_1512_1_1935 ec59007_1512_1_1837 Bool.false Bool.false (ec59007_1512_1_3750 p r c d i)

private theorem ec59007_1512_1_3761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_99 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_453 p d) ec59007_1512_1_508) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add ec59007_1512_1_1073 ec59007_1512_1_1442) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2740 p d i (ec59007_1512_1_3572 p d i)

private theorem ec59007_1512_1_3763 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT ec59007_1512_1_519 ec59007_1512_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_970 ec59007_1512_1_920) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3190 p c i (ec59007_1512_1_3202 p c i)

private theorem ec59007_1512_1_3764 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_970 ec59007_1512_1_920) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3763 p c i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

private theorem ec59007_1512_1_3768 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 131071)) ec59007_1512_1_1467) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1467 Bool.true (nat_lit 131071) (ec59007_1512_1_3764 p c i)

private theorem ec59007_1512_1_3792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1625 ec59007_1512_1_1710) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3447 p c i (ec59007_1512_1_3135 p c i)

private theorem ec59007_1512_1_3795 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) ec59007_1512_1_1938 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1975 ec59007_1512_1_1938) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i ec59007_1512_1_1975 ec59007_1512_1_1938 Bool.false Bool.false (ec59007_1512_1_3792 p c i)

private theorem ec59007_1512_1_3803 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_479 r) ec59007_1512_1_511) (Nat.add ec59007_1512_1_1129 ec59007_1512_1_1025) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3234 p r c d i (ec59007_1512_1_3425 p r c d i)

private theorem ec59007_1512_1_3804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_200 r) ec59007_1512_1_511) (Nat.add ec59007_1512_1_1131 ec59007_1512_1_1021) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3239 p r c d i (ec59007_1512_1_3438 p r c d i)

private theorem ec59007_1512_1_3805 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (Nat.add (Nat.add ec59007_1512_1_2362 ec59007_1512_1_2374) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec59007_1512_1_1152) ec59007_1512_1_1051)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (Nat.add ec59007_1512_1_2362 ec59007_1512_1_2374) s → @LE.le Real Real.instLE (ec59007_1512_1_451 r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1512_1_139 r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3472 p r c d i (ec59007_1512_1_3213 p r c d i)

private theorem ec59007_1512_1_3806 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (Nat.add (Nat.add ec59007_1512_1_2362 ec59007_1512_1_2374) (Nat.mul (Nat.succ (nat_lit 99)) (Nat.add (Nat.mul (nat_lit 2) ec59007_1512_1_1152) ec59007_1512_1_1051)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (Nat.add ec59007_1512_1_2362 ec59007_1512_1_2374) s → @LE.le Real Real.instLE (ec59007_1512_1_451 r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1512_1_139 r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3805 p r c d i (nat_lit 99)

private theorem ec59007_1512_1_3807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (Nat.add ec59007_1512_1_2362 ec59007_1512_1_2374) s → @LE.le Real Real.instLE (ec59007_1512_1_451 r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1512_1_139 r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3806 p r c d i ((by decide +kernel))

private theorem ec59007_1512_1_3808 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856523388480) ec59007_1512_1_938 (ec59007_1512_1_2289 p r c d i)) (Nat.add ec59007_1512_1_2362 ec59007_1512_1_2374) Bool.true → @LE.le Real Real.instLE (ec59007_1512_1_451 r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1512_1_139 r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3807 p r c d i Bool.true

private theorem ec59007_1512_1_3810 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_479 r) ec59007_1512_1_511) (Nat.add ec59007_1512_1_1116 ec59007_1512_1_1021) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3272 p r c d i (ec59007_1512_1_3438 p r c d i)

private theorem ec59007_1512_1_3820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2294 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_721 p r c) ec59007_1512_1_511) (Nat.add ec59007_1512_1_1084 ec59007_1512_1_1025) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3325 p r c d i (ec59007_1512_1_3425 p r c d i)

private theorem ec59007_1512_1_3827 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2327 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_721 p r c) ec59007_1512_1_511) (Nat.add ec59007_1512_1_1108 ec59007_1512_1_1030) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3319 p r c d i (ec59007_1512_1_3456 p r c d i)

private theorem ec59007_1512_1_3833 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_721 p r c) ec59007_1512_1_511) (Nat.add ec59007_1512_1_1066 ec59007_1512_1_1021) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3355 p r c d i (ec59007_1512_1_3438 p r c d i)

private theorem ec59007_1512_1_3853 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_721 p r c) (ec59007_1512_1_677 p r c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add ec59007_1512_1_1092 ec59007_1512_1_1712) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3327 p r c d i (ec59007_1512_1_3536 p r c d i)

private theorem ec59007_1512_1_3854 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_721 p r c) (ec59007_1512_1_677 p r c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1103 ec59007_1512_1_1727) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3324 p r c d i (ec59007_1512_1_3538 p r c d i)

private theorem ec59007_1512_1_3858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (Nat.add (Nat.add ec59007_1512_1_2361 ec59007_1512_1_2375) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec59007_1512_1_1074) ec59007_1512_1_1020)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (Nat.add ec59007_1512_1_2361 ec59007_1512_1_2375) s → @LE.le Real Real.instLE (ec59007_1512_1_602 r c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1512_1_451 r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3512 p r c d i (ec59007_1512_1_3370 p r c d i)

private theorem ec59007_1512_1_3859 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (Nat.add (Nat.add ec59007_1512_1_2361 ec59007_1512_1_2375) (Nat.mul (Nat.succ (nat_lit 299)) (Nat.add (Nat.mul (nat_lit 2) ec59007_1512_1_1074) ec59007_1512_1_1020)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (Nat.add ec59007_1512_1_2361 ec59007_1512_1_2375) s → @LE.le Real Real.instLE (ec59007_1512_1_602 r c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1512_1_451 r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3858 p r c d i (nat_lit 299)

private theorem ec59007_1512_1_3860 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (Nat.add ec59007_1512_1_2361 ec59007_1512_1_2375) s → @LE.le Real Real.instLE (ec59007_1512_1_602 r c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1512_1_451 r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3859 p r c d i ((by decide +kernel))

private theorem ec59007_1512_1_3861 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1170992241963728331716312917856470963480) ec59007_1512_1_936 (ec59007_1512_1_2292 p r c d i)) (Nat.add ec59007_1512_1_2361 ec59007_1512_1_2375) Bool.true → @LE.le Real Real.instLE (ec59007_1512_1_602 r c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1512_1_451 r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3860 p r c d i Bool.true

private theorem ec59007_1512_1_3862 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_99 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_452 p c) ec59007_1512_1_508) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1100 ec59007_1512_1_1490) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2944 p c i (ec59007_1512_1_3726 p c i)

private theorem ec59007_1512_1_3871 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_721 p r c) (ec59007_1512_1_677 p r c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1070 ec59007_1512_1_1700) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3356 p r c d i (ec59007_1512_1_3568 p r c d i)

private theorem ec59007_1512_1_3887 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1672 ec59007_1512_1_1906) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3310 p c i (ec59007_1512_1_3651 p c i)

private theorem ec59007_1512_1_3892 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT (ec59007_1512_1_802 p r c d) (ec59007_1512_1_935 p r c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add ec59007_1512_1_1402 ec59007_1512_1_1527) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2595 p r c d i (ec59007_1512_1_3820 p r c d i)

private theorem ec59007_1512_1_3893 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) ec59007_1512_1_2041 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_2030 ec59007_1512_1_2041) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i ec59007_1512_1_2030 ec59007_1512_1_2041 Bool.false Bool.false (ec59007_1512_1_3887 p c i)

private theorem ec59007_1512_1_3897 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT (ec59007_1512_1_802 p r c d) (ec59007_1512_1_935 p r c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1406 ec59007_1512_1_1531) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2604 p r c d i (ec59007_1512_1_3827 p r c d i)

private theorem ec59007_1512_1_3898 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT (ec59007_1512_1_802 p r c d) (ec59007_1512_1_935 p r c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1411 ec59007_1512_1_1521) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2596 p r c d i (ec59007_1512_1_3833 p r c d i)

private theorem ec59007_1512_1_3909 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT (ec59007_1512_1_621 r c) (ec59007_1512_1_905 r c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add ec59007_1512_1_1053 ec59007_1512_1_1688) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3463 p r c d i (ec59007_1512_1_3652 p r c d i)

private theorem ec59007_1512_1_3921 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1554 ec59007_1512_1_1582) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3656 p c i (ec59007_1512_1_3570 p c i)

private theorem ec59007_1512_1_3922 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_950 ec59007_1512_1_1479) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3258 p c i (ec59007_1512_1_3768 p c i)

private theorem ec59007_1512_1_3933 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_479 r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_200 r) ec59007_1512_1_511) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1120 ec59007_1512_1_1552) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3274 p r c d i (ec59007_1512_1_3804 p r c d i)

private theorem ec59007_1512_1_3934 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_620 r c) (ec59007_1512_1_737 r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add ec59007_1512_1_1109 ec59007_1512_1_1547) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3299 p r c d i (ec59007_1512_1_3803 p r c d i)

private theorem ec59007_1512_1_3942 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_620 r c) (ec59007_1512_1_737 r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1095 ec59007_1512_1_1540) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3332 p r c d i (ec59007_1512_1_3810 p r c d i)

private theorem ec59007_1512_1_4007 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1975 ec59007_1512_1_1938) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3795 p c i (ec59007_1512_1_3921 p c i)

private theorem ec59007_1512_1_4081 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : Nat), @Eq Real (ec59007_1512_1_581 p r) (ec59007_1512_1_581 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : Nat) ↦ ec59007_1512_1_593 p r

private theorem ec59007_1512_1_4084 :
    ∀ (r c : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_602 r c) :=
  fun (r c : Nat) ↦ ec59007_1512_1_2380 r c

private theorem ec59007_1512_1_4089 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec59007_1512_1_16 p i)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec59007_1512_1_16 p i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec59007_1512_1_16 p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_252 p i

private theorem ec59007_1512_1_4092 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (b : Real), (@LE.le Real Real.instLE (ec59007_1512_1_16 p i) b → False) → (@LT.lt Real Real.instLT b (ec59007_1512_1_16 p i) → False) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_58 p i

private theorem ec59007_1512_1_4094 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i) ec59007_1512_1_0 (ec59007_1512_1_198 p i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1233 p d i

private theorem ec59007_1512_1_4095 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_92 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_660 p d i

private theorem ec59007_1512_1_4097 :
    ∀ (r c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d)) (ec59007_1512_1_725 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_184 ec59007_1512_1_106) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_1904 r c d

private theorem ec59007_1512_1_4098 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_602 r c) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LT.lt Real Real.instLT (ec59007_1512_1_602 r c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_602 r c) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_1512_1_602 r c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_602 r c) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LE.le Real Real.instLE (ec59007_1512_1_602 r c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_602 r c) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_1512_1_602 r c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LE.le Real Real.instLE (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_602 r c) → @LE.le Real Real.instLE (ec59007_1512_1_602 r c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_40 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_602 r c)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_40 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_602 r c)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ ec59007_1512_1_648 p r c

private theorem ec59007_1512_1_4100 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 4)) (ec59007_1512_1_602 r c))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 4)) (ec59007_1512_1_700 p r c)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ ec59007_1512_1_1369 p r c

private theorem ec59007_1512_1_4103 :
    ∀ (r c d : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec59007_1512_1_602 r c) (ec59007_1512_1_95 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_602 r c) (ec59007_1512_1_95 d)) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_659 r c d

private theorem ec59007_1512_1_4104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat), @Eq Real (ec59007_1512_1_700 p r c) (ec59007_1512_1_700 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ ec59007_1512_1_713 p r c

private theorem ec59007_1512_1_4105 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_596 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_596 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_92 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_663 p c i

private theorem ec59007_1512_1_4106 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_596 p c i) ec59007_1512_1_92 (ec59007_1512_1_596 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_654 p c i

private theorem ec59007_1512_1_4107 :
    ∀ (r c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_184 d_1) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_1273 r c d

private theorem ec59007_1512_1_4108 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i

private theorem ec59007_1512_1_4110 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i

private theorem ec59007_1512_1_4111 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_596 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_596 p c i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_92 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_656 p c i

private theorem ec59007_1512_1_4112 :
    ∀ (r c d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1272 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1272 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_1290 r c d

private theorem ec59007_1512_1_4113 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2211 p d i

private theorem ec59007_1512_1_4115 :
    ∀ (r c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_184 d_1) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_1278 r c d

private theorem ec59007_1512_1_4116 :
    ∀ (r c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) ec59007_1512_1_106 (ec59007_1512_1_754 r c d) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_1905 r c d

private theorem ec59007_1512_1_4118 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_596 p c i) ec59007_1512_1_0 (ec59007_1512_1_198 p i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1230 p c i

private theorem ec59007_1512_1_4120 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_92 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_657 p d i

private theorem ec59007_1512_1_4121 :
    ∀ (r c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) ec59007_1512_1_34 (ec59007_1512_1_323 d) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_2003 r c d

private theorem ec59007_1512_1_4122 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2212 p d i

private theorem ec59007_1512_1_4125 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i) ec59007_1512_1_92 (ec59007_1512_1_591 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_664 p d i

private theorem ec59007_1512_1_4126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @Eq Real (ec59007_1512_1_790 p r c d) (ec59007_1512_1_790 p r c d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ ec59007_1512_1_791 p r c d

private theorem ec59007_1512_1_4133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) ec59007_1512_1_243 (ec59007_1512_1_1511 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2054 p r c d i

private theorem ec59007_1512_1_4135 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) ec59007_1512_1_84 (ec59007_1512_1_927 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2169 p r c d i

private theorem ec59007_1512_1_4136 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1632 p r c d i

private theorem ec59007_1512_1_4137 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2244 p r c d i

private theorem ec59007_1512_1_4139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1635 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1635 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1635 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1636 p r c d i

private theorem ec59007_1512_1_4140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) ec59007_1512_1_169 (ec59007_1512_1_1346 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1993 p r c d i

private theorem ec59007_1512_1_4141 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2323 p r c d i

private theorem ec59007_1512_1_4143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1502 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1502 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1504 p r c d i

private theorem ec59007_1512_1_4144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) ec59007_1512_1_151 (ec59007_1512_1_1347 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2122 p r c d i

private theorem ec59007_1512_1_4145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_268 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1503 p r c d i

private theorem ec59007_1512_1_4146 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) ec59007_1512_1_110 (ec59007_1512_1_916 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2084 p r c d i

private theorem ec59007_1512_1_4148 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_303 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1628 p r c d i

private theorem ec59007_1512_1_4149 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1502 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1502 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1502 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1507 p r c d i

private theorem ec59007_1512_1_4151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_268 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1499 p r c d i

private theorem ec59007_1512_1_4152 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2321 p r c d i

private theorem ec59007_1512_1_4153 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2299 p r c d i

private theorem ec59007_1512_1_4154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1501 p r c d i

private theorem ec59007_1512_1_4155 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) ec59007_1512_1_6 (ec59007_1512_1_833 p r c d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2196 p r c d i

private theorem ec59007_1512_1_4156 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2236 p r c d i

private theorem ec59007_1512_1_4157 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2339 p r c d i

private theorem ec59007_1512_1_4158 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1635 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1635 p r c d i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1635 p r c d i) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1639 p r c d i

private theorem ec59007_1512_1_4159 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1502 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1502 p r c d i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1502 p r c d i) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1508 p r c d i

private theorem ec59007_1512_1_4160 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1635 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1635 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1638 p r c d i

private theorem ec59007_1512_1_4162 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2332 p r c d i

private theorem ec59007_1512_1_4163 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_303 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_1633 p r c d i

private theorem ec59007_1512_1_4165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2303 p r c d i

private theorem ec59007_1512_1_4166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i)) (ec59007_1512_1_790 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_268 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2155 p r c d i

private theorem ec59007_1512_1_4167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), Not (@LE.le Real Real.instLE (ec59007_1512_1_790 p r c d) (ec59007_1512_1_16 p i)) → @LT.lt Real Real.instLT (ec59007_1512_1_16 p i) (ec59007_1512_1_790 p r c d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (h : Not (@LE.le Real Real.instLE (ec59007_1512_1_790 p r c d) (ec59007_1512_1_16 p i))) ↦ ec59007_1512_1_826 p r c d i h

private theorem ec59007_1512_1_4179 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4108 p c i

private theorem ec59007_1512_1_4180 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_596 p c i) ec59007_1512_1_92 (ec59007_1512_1_596 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4106 p c i

private theorem ec59007_1512_1_4181 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4110 p c i

private theorem ec59007_1512_1_4182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_596 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_596 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_92 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4105 p c i

private theorem ec59007_1512_1_4183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_596 p c i) ec59007_1512_1_0 (ec59007_1512_1_198 p i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4118 p c i

private theorem ec59007_1512_1_4185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_596 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_596 p c i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_92 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4111 p c i

private theorem ec59007_1512_1_4195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : Nat), @Eq Real (ec59007_1512_1_581 p r) (ec59007_1512_1_581 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : Nat) ↦ ec59007_1512_1_4081 p r

private theorem ec59007_1512_1_4196 :
    ∀ (r c : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_602 r c) :=
  fun (r c : Nat) ↦ ec59007_1512_1_4084 r c

private theorem ec59007_1512_1_4199 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_602 r c) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LT.lt Real Real.instLT (ec59007_1512_1_602 r c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_602 r c) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_1512_1_602 r c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_602 r c) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LE.le Real Real.instLE (ec59007_1512_1_602 r c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_602 r c) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_1512_1_602 r c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LE.le Real Real.instLE (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_602 r c) → @LE.le Real Real.instLE (ec59007_1512_1_602 r c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_40 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_602 r c)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_40 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_602 r c)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ ec59007_1512_1_4098 p r c

private theorem ec59007_1512_1_4201 :
    ∀ (r c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_184 d_1) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4107 r c d

private theorem ec59007_1512_1_4202 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 4)) (ec59007_1512_1_602 r c))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 4)) (ec59007_1512_1_700 p r c)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ ec59007_1512_1_4100 p r c

private theorem ec59007_1512_1_4203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat), @Eq Real (ec59007_1512_1_700 p r c) (ec59007_1512_1_700 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ ec59007_1512_1_4104 p r c

private theorem ec59007_1512_1_4204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4113 p d i

private theorem ec59007_1512_1_4205 :
    ∀ (r c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) ec59007_1512_1_34 (ec59007_1512_1_323 d) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4121 r c d

private theorem ec59007_1512_1_4206 :
    ∀ (r c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_184 d_1) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4115 r c d

private theorem ec59007_1512_1_4208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i) ec59007_1512_1_92 (ec59007_1512_1_591 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4125 p d i

private theorem ec59007_1512_1_4210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i) ec59007_1512_1_0 (ec59007_1512_1_198 p i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4094 p d i

private theorem ec59007_1512_1_4211 :
    ∀ (r c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d)) (ec59007_1512_1_725 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_184 ec59007_1512_1_106) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4097 r c d

private theorem ec59007_1512_1_4213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_92 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4095 p d i

private theorem ec59007_1512_1_4218 :
    ∀ (r c d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1272 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1272 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4112 r c d

private theorem ec59007_1512_1_4220 :
    ∀ (r c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) ec59007_1512_1_106 (ec59007_1512_1_754 r c d) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4116 r c d

private theorem ec59007_1512_1_4221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_92 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4120 p d i

private theorem ec59007_1512_1_4222 :
    ∀ (r c d : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec59007_1512_1_602 r c) (ec59007_1512_1_95 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_602 r c) (ec59007_1512_1_95 d)) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4103 r c d

private theorem ec59007_1512_1_4223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4122 p d i

private theorem ec59007_1512_1_4224 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @Eq Real (ec59007_1512_1_790 p r c d) (ec59007_1512_1_790 p r c d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ ec59007_1512_1_4126 p r c d

private theorem ec59007_1512_1_4231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) ec59007_1512_1_169 (ec59007_1512_1_1346 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4140 p r c d i

private theorem ec59007_1512_1_4232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i)) (ec59007_1512_1_790 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_268 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4166 p r c d i

private theorem ec59007_1512_1_4233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1635 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1635 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1635 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4139 p r c d i

private theorem ec59007_1512_1_4234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1635 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1635 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4160 p r c d i

private theorem ec59007_1512_1_4235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4162 p r c d i

private theorem ec59007_1512_1_4236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4152 p r c d i

private theorem ec59007_1512_1_4237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) ec59007_1512_1_243 (ec59007_1512_1_1511 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4133 p r c d i

private theorem ec59007_1512_1_4238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1502 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1502 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1502 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4149 p r c d i

private theorem ec59007_1512_1_4239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_268 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4151 p r c d i

private theorem ec59007_1512_1_4240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4165 p r c d i

private theorem ec59007_1512_1_4243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_303 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4148 p r c d i

private theorem ec59007_1512_1_4244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4141 p r c d i

private theorem ec59007_1512_1_4245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_268 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4145 p r c d i

private theorem ec59007_1512_1_4247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) ec59007_1512_1_110 (ec59007_1512_1_916 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4146 p r c d i

private theorem ec59007_1512_1_4248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4137 p r c d i

private theorem ec59007_1512_1_4249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4153 p r c d i

private theorem ec59007_1512_1_4250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) ec59007_1512_1_6 (ec59007_1512_1_833 p r c d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4155 p r c d i

private theorem ec59007_1512_1_4252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4154 p r c d i

private theorem ec59007_1512_1_4253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_303 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4163 p r c d i

private theorem ec59007_1512_1_4254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4156 p r c d i

private theorem ec59007_1512_1_4255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1502 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1502 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4143 p r c d i

private theorem ec59007_1512_1_4256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) ec59007_1512_1_84 (ec59007_1512_1_927 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4135 p r c d i

private theorem ec59007_1512_1_4258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1502 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1502 p r c d i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1502 p r c d i) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4159 p r c d i

private theorem ec59007_1512_1_4260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1635 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1635 p r c d i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1635 p r c d i) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4158 p r c d i

private theorem ec59007_1512_1_4261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) ec59007_1512_1_151 (ec59007_1512_1_1347 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4144 p r c d i

private theorem ec59007_1512_1_4263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4136 p r c d i

private theorem ec59007_1512_1_4264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4157 p r c d i

private theorem ec59007_1512_1_4265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), Not (@LE.le Real Real.instLE (ec59007_1512_1_790 p r c d) (ec59007_1512_1_16 p i)) → @LT.lt Real Real.instLT (ec59007_1512_1_16 p i) (ec59007_1512_1_790 p r c d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (h : Not (@LE.le Real Real.instLE (ec59007_1512_1_790 p r c d) (ec59007_1512_1_16 p i))) ↦ ec59007_1512_1_4167 p r c d i h

private theorem ec59007_1512_1_4277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_92 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4221 p d i

private theorem ec59007_1512_1_4278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4223 p d i

private theorem ec59007_1512_1_4279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2201 p d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4204 p d i

private theorem ec59007_1512_1_4281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i) ec59007_1512_1_92 (ec59007_1512_1_591 p d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4208 p d i

private theorem ec59007_1512_1_4282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i) ec59007_1512_1_0 (ec59007_1512_1_198 p i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4210 p d i

private theorem ec59007_1512_1_4283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec59007_1512_1_92 (ec59007_1512_1_591 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_92 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4213 p d i

private theorem ec59007_1512_1_4289 :
    ∀ (r c : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_602 r c) :=
  fun (r c : Nat) ↦ ec59007_1512_1_4196 r c

private theorem ec59007_1512_1_4292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : Nat), @Eq Real (ec59007_1512_1_581 p r) (ec59007_1512_1_581 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : Nat) ↦ ec59007_1512_1_4195 p r

private theorem ec59007_1512_1_4295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 4)) (ec59007_1512_1_602 r c))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 4)) (ec59007_1512_1_700 p r c)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ ec59007_1512_1_4202 p r c

private theorem ec59007_1512_1_4296 :
    ∀ (r c d : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec59007_1512_1_602 r c) (ec59007_1512_1_95 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1512_1_602 r c) (ec59007_1512_1_95 d)) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4222 r c d

private theorem ec59007_1512_1_4298 :
    ∀ (r c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_184 d_1) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4201 r c d

private theorem ec59007_1512_1_4299 :
    ∀ (r c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) ec59007_1512_1_106 (ec59007_1512_1_754 r c d) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4220 r c d

private theorem ec59007_1512_1_4301 :
    ∀ (r c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d)) (ec59007_1512_1_725 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_184 ec59007_1512_1_106) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4211 r c d

private theorem ec59007_1512_1_4302 :
    ∀ (r c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_184 d_1) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4206 r c d

private theorem ec59007_1512_1_4303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat), @Eq Real (ec59007_1512_1_700 p r c) (ec59007_1512_1_700 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ ec59007_1512_1_4203 p r c

private theorem ec59007_1512_1_4304 :
    ∀ (r c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) ec59007_1512_1_34 (ec59007_1512_1_323 d) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4205 r c d

private theorem ec59007_1512_1_4306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_602 r c) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LT.lt Real Real.instLT (ec59007_1512_1_602 r c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_602 r c) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_1512_1_602 r c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_602 r c) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LE.le Real Real.instLE (ec59007_1512_1_602 r c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_602 r c) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_1512_1_602 r c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_40 p) → @LE.le Real Real.instLE (ec59007_1512_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_602 r c) → @LE.le Real Real.instLE (ec59007_1512_1_602 r c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_40 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_602 r c)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1512_1_40 p) (ec59007_1512_1_602 r c))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_40 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_602 r c)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c : Nat) ↦ ec59007_1512_1_4199 p r c

private theorem ec59007_1512_1_4307 :
    ∀ (r c d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1272 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1272 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4218 r c d

private theorem ec59007_1512_1_4316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @Eq Real (ec59007_1512_1_790 p r c d) (ec59007_1512_1_790 p r c d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) ↦ ec59007_1512_1_4224 p r c d

private theorem ec59007_1512_1_4320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1635 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1635 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4234 p r c d i

private theorem ec59007_1512_1_4323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4264 p r c d i

private theorem ec59007_1512_1_4324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) ec59007_1512_1_151 (ec59007_1512_1_1347 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4261 p r c d i

private theorem ec59007_1512_1_4326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4249 p r c d i

private theorem ec59007_1512_1_4327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4244 p r c d i

private theorem ec59007_1512_1_4328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) ec59007_1512_1_84 (ec59007_1512_1_927 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4256 p r c d i

private theorem ec59007_1512_1_4329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_268 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4239 p r c d i

private theorem ec59007_1512_1_4331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2327 p r c d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4235 p r c d i

private theorem ec59007_1512_1_4332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1635 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1635 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1635 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4233 p r c d i

private theorem ec59007_1512_1_4334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) ec59007_1512_1_243 (ec59007_1512_1_1511 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4237 p r c d i

private theorem ec59007_1512_1_4335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i)) (ec59007_1512_1_790 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_268 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4232 p r c d i

private theorem ec59007_1512_1_4336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1635 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1635 p r c d i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1635 p r c d i) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4260 p r c d i

private theorem ec59007_1512_1_4337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4248 p r c d i

private theorem ec59007_1512_1_4338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1502 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1502 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4255 p r c d i

private theorem ec59007_1512_1_4339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2233 p r c d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4254 p r c d i

private theorem ec59007_1512_1_4340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_268 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4245 p r c d i

private theorem ec59007_1512_1_4341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4252 p r c d i

private theorem ec59007_1512_1_4342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1502 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1502 p r c d i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1502 p r c d i) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4258 p r c d i

private theorem ec59007_1512_1_4343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) ec59007_1512_1_169 (ec59007_1512_1_1346 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4231 p r c d i

private theorem ec59007_1512_1_4344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4263 p r c d i

private theorem ec59007_1512_1_4345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4236 p r c d i

private theorem ec59007_1512_1_4346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) ec59007_1512_1_6 (ec59007_1512_1_833 p r c d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4250 p r c d i

private theorem ec59007_1512_1_4348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2294 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4240 p r c d i

private theorem ec59007_1512_1_4350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1502 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1502 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1502 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4238 p r c d i

private theorem ec59007_1512_1_4351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_303 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4253 p r c d i

private theorem ec59007_1512_1_4352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_303 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4243 p r c d i

private theorem ec59007_1512_1_4353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) ec59007_1512_1_110 (ec59007_1512_1_916 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4247 p r c d i

private theorem ec59007_1512_1_4354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), Not (@LE.le Real Real.instLE (ec59007_1512_1_790 p r c d) (ec59007_1512_1_16 p i)) → @LT.lt Real Real.instLT (ec59007_1512_1_16 p i) (ec59007_1512_1_790 p r c d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (h : Not (@LE.le Real Real.instLE (ec59007_1512_1_790 p r c d) (ec59007_1512_1_16 p i))) ↦ ec59007_1512_1_4265 p r c d i h

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Layout dimensions meet the marked tensor height criterion. -/
lemma tall_height_q842_oai (r c d : ℕ) (hr : log r ≤ p.X ^ 5) (hc : log c ≤ p.X ^ 5)
    (hd : log d ≤ p.H ^ 3) (i : p.Label) :
    Cost.threshold p.σ * (1 + log r + log c + log d) ≤ p.height i := by
  have lo : p.T * p.X ^ 995 ≤ p.height i := by
    cases i
    · rw [Params.height]
      exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec59007_1470_1_87 p) (ec59007_1470_1_55 p)) (ec59007_1470_1_447_q842 p))
    · exact le_rfl
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec59007_1512_1_790 p r c d) (ec59007_1512_1_16 p i)) fun (h : Not (@LE.le Real Real.instLE (ec59007_1512_1_790 p r c d) (ec59007_1512_1_16 p i))) ↦ ec59007_1512_1_4092 p i (ec59007_1512_1_4083 p c) (fun (h_1 : ec59007_1512_1_4087 p i (ec59007_1512_1_4083 p c)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) (Nat.add ec59007_1512_1_2358 ec59007_1512_1_2364) (ec59007_1512_1_4179 p c i ec59007_1512_1_2358 ec59007_1512_1_2364 Bool.true Bool.true (ec59007_1512_1_4179 p c i ec59007_1512_1_2166 ec59007_1512_1_2254 Bool.true Bool.false (ec59007_1512_1_4179 p c i ec59007_1512_1_1988 ec59007_1512_1_2092 Bool.true Bool.false (ec59007_1512_1_4179 p c i ec59007_1512_1_1764 ec59007_1512_1_1701 Bool.false Bool.true (ec59007_1512_1_4181 p c i ec59007_1512_1_1751 Bool.false (nat_lit 6553599) (ec59007_1512_1_2860 p c i (ec59007_1512_1_558_q842 p (ec59007_1512_1_87 p (ec59007_1512_1_2401 p r c d (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4177 p i) (ec59007_1512_1_4130 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4177 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1
    ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4167 p r c d i h))))))) (ec59007_1512_1_3922 p c i)) (ec59007_1512_1_4007 p c i)) (ec59007_1512_1_4037_q842 p c i)) (ec59007_1512_1_4059_q842 p c i (ec59007_1512_1_4179 p c i ec59007_1512_1_2143 ec59007_1512_1_2114 Bool.false Bool.true (ec59007_1512_1_3893 p c i (ec59007_1512_1_4179 p c i ec59007_1512_1_1643 ec59007_1512_1_1929 Bool.false Bool.false (ec59007_1512_1_4181 p c i ec59007_1512_1_1630 Bool.false (nat_lit 6553599) (ec59007_1512_1_3328 p c i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1512_1_616 p) (ec59007_1512_1_4177 p i) lo (ec59007_1512_1_2367 p)))) (ec59007_1512_1_3359_q842 p c i))) (ec59007_1512_1_3938_q842 p c hc i (ec59007_1512_1_4179 p c i ec59007_1512_1_1870 ec59007_1512_1_1806 Bool.false Bool.false (ec59007_1512_1_4181 p c i ec59007_1512_1_1864 Bool.false (nat_lit 6553599) (ec59007_1512_1_3751 p c i ((ec59007_1512_1_101 p (ec59007_1512_1_137 c)).2.2.2.2.2.2.2.2.2.2.1 (ec59007_1512_1_179 (ec59007_1512_1_596 p c i) ec59007_1512_1_584 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4178 p c) (nat_lit 0) ec59007_1512_1_264 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_1512_1_4184 p c i)) (ec59007_1512_1_4182 p c i ec59007_1512_1_0 (ec59007_1512_1_4178 p c) (ec59007_1512_1_4176 p i)
    (ec59007_1512_1_4180 p c i)) (nat_lit 3) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_4184 p c i) ec59007_1512_1_249 ec59007_1512_1_455 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_4184 p c i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4177 p i) (nat_lit 0) ec59007_1512_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1512_1_4184 p c i)) (ec59007_1512_1_4185 p c i (nat_lit 1) (ec59007_1512_1_4177 p i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec59007_1512_1_4183 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4177 p i) (ec59007_1512_1_2367 p) lo)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_4184 p c i) (ec59007_1512_1_4177 p i) (ec59007_1512_1_4083 p c) ec59007_1512_1_148 ec59007_1512_1_330 (ec59007_1512_1_4182 p c i (nat_lit 1) (ec59007_1512_1_4177 p i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec59007_1512_1_4183 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1512_1_4184 p c i) (ec59007_1512_1_4178 p c) ec59007_1512_1_261 (nat_lit 4) (ec59007_1512_1_4185 p c i ec59007_1512_1_0 (ec59007_1512_1_4178 p c) (ec59007_1512_1_4176 p i) (ec59007_1512_1_4180 p c i))) h_1)))))) (ec59007_1512_1_4181 p c i ec59007_1512_1_1800 Bool.false
    (nat_lit 6553599) (ec59007_1512_1_3862 p c i (ec59007_1512_1_4089 p i (ec59007_1512_1_4178 p c) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4177 p i) (ec59007_1512_1_2367 p) lo) h_1)))))))) ((by decide +kernel))) fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec59007_1512_1_4083 p c) (ec59007_1512_1_4093 p i)) ↦ ec59007_1512_1_4092 p i (ec59007_1512_1_4190 p d) (fun (h_2 : ec59007_1512_1_4087 p i (ec59007_1512_1_4190 p d)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 220254291792556280439161536971628871680) ec59007_1512_1_811 (ec59007_1512_1_2193 p d i) (Nat.add ec59007_1512_1_2347 ec59007_1512_1_2359) (ec59007_1512_1_4055_q842 p d hd i (ec59007_1512_1_4045_q842 p d i (ec59007_1512_1_4279 p d i ec59007_1512_1_2075 ec59007_1512_1_2124 Bool.false Bool.true (ec59007_1512_1_3495 p d i (ec59007_1512_1_4279 p d i ec59007_1512_1_1670 ec59007_1512_1_1591 Bool.false Bool.false (ec59007_1512_1_4278 p d i ec59007_1512_1_1655 Bool.false (nat_lit 6553599) (ec59007_1512_1_2756 p d i (ec59007_1512_1_558_q842 p (ec59007_1512_1_87 p (ec59007_1512_1_2401 p r c d (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4275 p i) (ec59007_1512_1_4226 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p)
    (ec59007_1512_1_4275 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4265 p r c d i h))))))) (ec59007_1512_1_4278 p d i ec59007_1512_1_1579 Bool.false (nat_lit 6553599) (ec59007_1512_1_3046 p d i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1512_1_616 p) (ec59007_1512_1_4275 p i) lo (ec59007_1512_1_2367 p)))))) (ec59007_1512_1_3901_q842 p d i (ec59007_1512_1_4279 p d i ec59007_1512_1_1833 ec59007_1512_1_1738 Bool.false Bool.false (ec59007_1512_1_4278 p d i ec59007_1512_1_1820 Bool.false (nat_lit 6553599) (ec59007_1512_1_3625 p d i ((ec59007_1512_1_101 p (ec59007_1512_1_144 d)).2.2.2.2.2.2.2.2.2.2.1 (ec59007_1512_1_179 (ec59007_1512_1_591 p d i) ec59007_1512_1_584 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4276 p d) (nat_lit 0) ec59007_1512_1_264 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_1512_1_4280 p d i)) (ec59007_1512_1_4283 p d i ec59007_1512_1_0 (ec59007_1512_1_4276 p d) (ec59007_1512_1_4274 p i) (ec59007_1512_1_4281 p d i)) (nat_lit 3) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_4280 p d i) ec59007_1512_1_249 ec59007_1512_1_455 Bool.true Bool.false
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_4280 p d i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4275 p i) (nat_lit 0) ec59007_1512_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1512_1_4280 p d i)) (ec59007_1512_1_4277 p d i (nat_lit 1) (ec59007_1512_1_4275 p i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec59007_1512_1_4282 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4275 p i) (ec59007_1512_1_2367 p) lo)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_4280 p d i) (ec59007_1512_1_4275 p i) (ec59007_1512_1_4190 p d) ec59007_1512_1_148 ec59007_1512_1_330 (ec59007_1512_1_4283 p d i (nat_lit 1) (ec59007_1512_1_4275 p i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec59007_1512_1_4282 p d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1512_1_4280 p d i) (ec59007_1512_1_4276 p d) ec59007_1512_1_261 (nat_lit 4) (ec59007_1512_1_4277 p d i ec59007_1512_1_0 (ec59007_1512_1_4276 p d) (ec59007_1512_1_4274 p i) (ec59007_1512_1_4281 p d i))) h_2)))))) (ec59007_1512_1_4278 p d i ec59007_1512_1_1728 Bool.false (nat_lit 6553599) (ec59007_1512_1_3761 p d i (ec59007_1512_1_4089 p i (ec59007_1512_1_4276 p d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (ec59007_1512_1_616 p) (ec59007_1512_1_4275 p i) (ec59007_1512_1_2367 p) lo) h_2)))))))) ((by decide +kernel))) fun (h_2 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec59007_1512_1_4190 p d) (ec59007_1512_1_4193 p i)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) (Nat.add ec59007_1512_1_2363 ec59007_1512_1_2371) (ec59007_1512_1_4076_q842 p r c d hr i (ec59007_1512_1_4067_q842 p r c d i (ec59007_1512_1_4345 p r c d i ec59007_1512_1_2156 ec59007_1512_1_2167 Bool.false Bool.true (ec59007_1512_1_4345 p r c d i ec59007_1512_1_2046 ec59007_1512_1_2060 Bool.false Bool.false (ec59007_1512_1_4345 p r c d i ec59007_1512_1_1832 ec59007_1512_1_1890 Bool.false Bool.false (ec59007_1512_1_4327 p r c d i ec59007_1512_1_1823 Bool.false (nat_lit 6553599) (ec59007_1512_1_3071 p r c d i (ec59007_1512_1_558_q842 p (ec59007_1512_1_87 p (ec59007_1512_1_2401 p r c d (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h))))))) (ec59007_1512_1_4327 p r c d i ec59007_1512_1_1888 Bool.false (nat_lit 6553599) (ec59007_1512_1_3871 p r c d i ((ec59007_1512_1_4306 p r c).2.2.2.2.2.2.2.2.2.2.1 ((ec59007_1512_1_4306 p r c).1 (ec59007_1512_1_87 p (ec59007_1512_1_2401 p r c d (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h)))) (ec59007_1512_1_4289 r c)))))) (ec59007_1512_1_4345 p r c d i ec59007_1512_1_1732 ec59007_1512_1_1949 Bool.false Bool.false (ec59007_1512_1_4327 p r c d i ec59007_1512_1_1711 Bool.false (nat_lit 6553599) (ec59007_1512_1_3592 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) lo (ec59007_1512_1_2367 p)))) (ec59007_1512_1_3618_q842 p r c d i))) (ec59007_1512_1_4345 p r c d i ec59007_1512_1_1969 ec59007_1512_1_2099 Bool.true Bool.true
    (ec59007_1512_1_4345 p r c d i ec59007_1512_1_1767 ec59007_1512_1_1563 Bool.true Bool.true (ec59007_1512_1_4327 p r c d i ec59007_1512_1_1749 Bool.true (nat_lit 6553599) (ec59007_1512_1_3458 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (ec59007_1512_1_4354 p r c d i h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) (ec59007_1512_1_2367 p) lo)))) (ec59007_1512_1_3891_q842 p r c d i)) (ec59007_1512_1_4345 p r c d i ec59007_1512_1_1883 ec59007_1512_1_2028 Bool.true Bool.false (ec59007_1512_1_4327 p r c d i ec59007_1512_1_1879 Bool.true (nat_lit 6553599) (ec59007_1512_1_3898 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt_q842 Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec59007_1512_1_4313 p r c d) (ec59007_1512_1_4308 p r c) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLt_q842 (ec59007_1512_1_40 p) (ec59007_1512_1_4311 r c d) (ec59007_1512_1_4288 r c) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1512_1_4308 p r c)) (ec59007_1512_1_4316 p r c d) (ec59007_1512_1_64 p (nat_lit 2) (ec59007_1512_1_4286 r c) (ec59007_1512_1_4308 p r c) (ec59007_1512_1_4303 p r c)) (ec59007_1512_1_87 p (ec59007_1512_1_2401 p r c d (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) (Nat.add ec59007_1512_1_676 ec59007_1512_1_551) (ec59007_1512_1_4311 r c d) (ec59007_1512_1_4288 r c) ec59007_1512_1_379
    (Nat.mul (nat_lit 2) ec59007_1512_1_305) (ec59007_1512_1_4301 r c d) (ec59007_1512_1_4307 r c d (ec59007_1512_1_4286 r c) ec59007_1512_1_305 (nat_lit 2) (ec59007_1512_1_4298 r c d ec59007_1512_1_34 (ec59007_1512_1_4286 r c) (ec59007_1512_1_323 d) (ec59007_1512_1_4299 r c d))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_4297 r c d) ec59007_1512_1_676 ec59007_1512_1_551 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_4297 r c d) ec59007_1512_1_645 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1512_1_4297 r c d) (ec59007_1512_1_4311 r c d) (ec59007_1512_1_4312 r c d) ec59007_1512_1_358 ec59007_1512_1_491 (ec59007_1512_1_4298 r c d ec59007_1512_1_106 (ec59007_1512_1_4311 r c d) (ec59007_1512_1_754 r c d) (ec59007_1512_1_1271 r c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_1512_1_4297 r c d) (ec59007_1512_1_4286 r c) (ec59007_1512_1_144 d) ec59007_1512_1_316 ec59007_1512_1_241 (ec59007_1512_1_4302 r c d ec59007_1512_1_34 (ec59007_1512_1_4286 r c) (ec59007_1512_1_323 d) (ec59007_1512_1_4299 r c d)) (ec59007_1512_1_4302 r c d (nat_lit 1) (ec59007_1512_1_144 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec59007_1512_1_4304 r c d))) (ec59007_1512_1_4296 r c d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_4297 r c d) (ec59007_1512_1_205 d) (ec59007_1512_1_4311 r c d) ec59007_1512_1_285 ec59007_1512_1_379
    (ec59007_1512_1_4307 r c d (ec59007_1512_1_144 d) ec59007_1512_1_260 (nat_lit 2) (ec59007_1512_1_4298 r c d (nat_lit 1) (ec59007_1512_1_144 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec59007_1512_1_4304 r c d))) (ec59007_1512_1_4301 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_1512_1_4311 r c d) (ec59007_1512_1_205 d) (ec59007_1512_1_2399 r c d (ec59007_1512_1_3755 p r c d i (ec59007_1512_1_4065_q842 p r c d hd i (ec59007_1512_1_4048_q842 p r c d i (ec59007_1512_1_4337 p r c d i ec59007_1512_1_2101 ec59007_1512_1_2103 Bool.false Bool.true (ec59007_1512_1_3663 p r c d i (ec59007_1512_1_4337 p r c d i ec59007_1512_1_1921 ec59007_1512_1_1677 Bool.false Bool.false (ec59007_1512_1_4339 p r c d i ec59007_1512_1_1918 Bool.false (nat_lit 6553599) (ec59007_1512_1_3022 p r c d i ((ec59007_1512_1_775 p r c d).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p)
    (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h))))) (ec59007_1512_1_4339 p r c d i ec59007_1512_1_1661 Bool.false (nat_lit 6553599) (ec59007_1512_1_2898 p r c d i (ec59007_1512_1_558_q842 p (ec59007_1512_1_87 p (ec59007_1512_1_2401 p r c d (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h))))))))) (ec59007_1512_1_4337 p r c d i ec59007_1512_1_2011 ec59007_1512_1_1926 Bool.false Bool.true (ec59007_1512_1_4337 p r c d i ec59007_1512_1_1583 ec59007_1512_1_1899 Bool.false Bool.false (ec59007_1512_1_4339 p r c d i ec59007_1512_1_1574 Bool.false (nat_lit 6553599) (ec59007_1512_1_3264 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) lo (ec59007_1512_1_2367 p)))) (ec59007_1512_1_3395_q842 p r c d i)) (ec59007_1512_1_4337 p r c d i ec59007_1512_1_1605 ec59007_1512_1_1484 Bool.true Bool.true
    (ec59007_1512_1_4339 p r c d i ec59007_1512_1_1594 Bool.true (nat_lit 6553599) (ec59007_1512_1_3178 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (ec59007_1512_1_4354 p r c d i h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) (ec59007_1512_1_2367 p) lo)))) (ec59007_1512_1_3776_q842 p r c d i)))))))))))))))) (ec59007_1512_1_4345 p r c d i ec59007_1512_1_1839 ec59007_1512_1_1847 Bool.false Bool.false (ec59007_1512_1_4327 p r c d i ec59007_1512_1_1835 Bool.false (nat_lit 6553599) (ec59007_1512_1_3942 p r c d i (ec59007_1512_1_119 (ec59007_1512_1_4286 r c) (ec59007_1512_1_451 r) (ec59007_1512_1_4289 r c) (ec59007_1512_1_3861 p r c d i (ec59007_1512_1_4073_q842 p r c d i (ec59007_1512_1_4071_q842 p r c d i (ec59007_1512_1_4323 p r c d i ec59007_1512_1_2158 ec59007_1512_1_2165 Bool.false Bool.true (ec59007_1512_1_4323 p r c d i ec59007_1512_1_2049 ec59007_1512_1_2059 Bool.false Bool.false (ec59007_1512_1_4323 p r c d i ec59007_1512_1_1834 ec59007_1512_1_1901 Bool.false Bool.false (ec59007_1512_1_4331 p r c d i ec59007_1512_1_1821 Bool.false (nat_lit 6553599) (ec59007_1512_1_3085 p r c d i (ec59007_1512_1_558_q842 p (ec59007_1512_1_87 p (ec59007_1512_1_2401 p r c d (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i)
    (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h))))))) (ec59007_1512_1_4331 p r c d i ec59007_1512_1_1898 Bool.false (nat_lit 6553599) (ec59007_1512_1_3854 p r c d i ((ec59007_1512_1_4306 p r c).2.2.2.2.2.2.2.2.2.2.1 ((ec59007_1512_1_4306 p r c).1 (ec59007_1512_1_87 p (ec59007_1512_1_2401 p r c d (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo)
    (ec59007_1512_1_4354 p r c d i h)))) (ec59007_1512_1_4289 r c)))))) (ec59007_1512_1_4323 p r c d i ec59007_1512_1_1735 ec59007_1512_1_1950 Bool.false Bool.false (ec59007_1512_1_4331 p r c d i ec59007_1512_1_1716 Bool.false (nat_lit 6553599) (ec59007_1512_1_3604 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) lo (ec59007_1512_1_2367 p)))) (ec59007_1512_1_3632_q842 p r c d i))) (ec59007_1512_1_4323 p r c d i ec59007_1512_1_1968 ec59007_1512_1_2097 Bool.true Bool.true (ec59007_1512_1_4323 p r c d i ec59007_1512_1_1763 ec59007_1512_1_1561 Bool.true Bool.true (ec59007_1512_1_4331 p r c d i ec59007_1512_1_1750 Bool.true (nat_lit 6553599) (ec59007_1512_1_3481 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (ec59007_1512_1_4354 p r c d i h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) (ec59007_1512_1_2367 p) lo)))) (ec59007_1512_1_3899_q842 p r c d i)) (ec59007_1512_1_4323 p r c d i ec59007_1512_1_1887 ec59007_1512_1_2022 Bool.true Bool.true (ec59007_1512_1_4331 p r c d i ec59007_1512_1_1884 Bool.true (nat_lit 6553599) (ec59007_1512_1_3897 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt_q842 Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec59007_1512_1_4313 p r c d) (ec59007_1512_1_4308 p r c)
    (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLt_q842 (ec59007_1512_1_40 p) (ec59007_1512_1_4311 r c d) (ec59007_1512_1_4288 r c) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1512_1_4308 p r c)) (ec59007_1512_1_4316 p r c d) (ec59007_1512_1_64 p (nat_lit 2) (ec59007_1512_1_4286 r c) (ec59007_1512_1_4308 p r c) (ec59007_1512_1_4303 p r c)) (ec59007_1512_1_87 p (ec59007_1512_1_2401 p r c d (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1
    (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) (Nat.add ec59007_1512_1_676 ec59007_1512_1_551) (ec59007_1512_1_4311 r c d) (ec59007_1512_1_4288 r c) ec59007_1512_1_379 (Nat.mul (nat_lit 2) ec59007_1512_1_305) (ec59007_1512_1_4301 r c d) (ec59007_1512_1_4307 r c d (ec59007_1512_1_4286 r c) ec59007_1512_1_305 (nat_lit 2) (ec59007_1512_1_4298 r c d ec59007_1512_1_34 (ec59007_1512_1_4286 r c) (ec59007_1512_1_323 d) (ec59007_1512_1_4299 r c d))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_4297 r c d) ec59007_1512_1_676 ec59007_1512_1_551 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_4297 r c d) ec59007_1512_1_645 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1512_1_4297 r c d) (ec59007_1512_1_4311 r c d) (ec59007_1512_1_4312 r c d) ec59007_1512_1_358 ec59007_1512_1_491 (ec59007_1512_1_4298 r c d ec59007_1512_1_106 (ec59007_1512_1_4311 r c d) (ec59007_1512_1_754 r c d) (ec59007_1512_1_1271 r c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842
    (ec59007_1512_1_4297 r c d) (ec59007_1512_1_4286 r c) (ec59007_1512_1_144 d) ec59007_1512_1_316 ec59007_1512_1_241 (ec59007_1512_1_4302 r c d ec59007_1512_1_34 (ec59007_1512_1_4286 r c) (ec59007_1512_1_323 d) (ec59007_1512_1_4299 r c d)) (ec59007_1512_1_4302 r c d (nat_lit 1) (ec59007_1512_1_144 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec59007_1512_1_4304 r c d))) (ec59007_1512_1_4296 r c d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_4297 r c d) (ec59007_1512_1_205 d) (ec59007_1512_1_4311 r c d) ec59007_1512_1_285 ec59007_1512_1_379 (ec59007_1512_1_4307 r c d (ec59007_1512_1_144 d) ec59007_1512_1_260 (nat_lit 2) (ec59007_1512_1_4298 r c d (nat_lit 1) (ec59007_1512_1_144 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec59007_1512_1_4304 r c d))) (ec59007_1512_1_4301 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_1512_1_4311 r c d) (ec59007_1512_1_205 d) (ec59007_1512_1_2399 r c d (ec59007_1512_1_3755 p r c d i (ec59007_1512_1_4065_q842 p r c d hd i (ec59007_1512_1_4048_q842 p r c d i (ec59007_1512_1_4337 p r c d i ec59007_1512_1_2101 ec59007_1512_1_2103 Bool.false Bool.true (ec59007_1512_1_3663 p r c d i (ec59007_1512_1_4337 p r c d i ec59007_1512_1_1921 ec59007_1512_1_1677 Bool.false Bool.false (ec59007_1512_1_4339 p r c d i ec59007_1512_1_1918 Bool.false (nat_lit 6553599) (ec59007_1512_1_3022 p r c d i ((ec59007_1512_1_775 p r c d).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h))))) (ec59007_1512_1_4339 p r c d i ec59007_1512_1_1661 Bool.false (nat_lit 6553599) (ec59007_1512_1_2898 p r c d i (ec59007_1512_1_558_q842 p (ec59007_1512_1_87 p (ec59007_1512_1_2401 p r c d (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h)))))))))
    (ec59007_1512_1_4337 p r c d i ec59007_1512_1_2011 ec59007_1512_1_1926 Bool.false Bool.true (ec59007_1512_1_4337 p r c d i ec59007_1512_1_1583 ec59007_1512_1_1899 Bool.false Bool.false (ec59007_1512_1_4339 p r c d i ec59007_1512_1_1574 Bool.false (nat_lit 6553599) (ec59007_1512_1_3264 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) lo (ec59007_1512_1_2367 p)))) (ec59007_1512_1_3395_q842 p r c d i)) (ec59007_1512_1_4337 p r c d i ec59007_1512_1_1605 ec59007_1512_1_1484 Bool.true Bool.true (ec59007_1512_1_4339 p r c d i ec59007_1512_1_1594 Bool.true (nat_lit 6553599) (ec59007_1512_1_3178 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (ec59007_1512_1_4354 p r c d i h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) (ec59007_1512_1_2367 p) lo)))) (ec59007_1512_1_3776_q842 p r c d i)))))))))))))))) (ec59007_1512_1_4323 p r c d i ec59007_1512_1_1690 ec59007_1512_1_1886 Bool.true Bool.true (ec59007_1512_1_4331 p r c d i ec59007_1512_1_1684 Bool.true (nat_lit 49) (ec59007_1512_1_3684 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_1512_1_4293 r c) (ec59007_1512_1_4310 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1512_1_4293 r c)
    (ec59007_1512_1_4310 r c d)) (ec59007_1512_1_4300 p r c) (ec59007_1512_1_4318 p r c d) (ec59007_1512_1_53 p (ec59007_1512_1_4293 r c) (ec59007_1512_1_4310 r c d) (ec59007_1512_1_4300 p r c) (ec59007_1512_1_4318 p r c d) (ec59007_1512_1_4295 p r c) (ec59007_1512_1_64 p (nat_lit 3) (ec59007_1512_1_4311 r c d) (ec59007_1512_1_4313 p r c d) (ec59007_1512_1_4316 p r c d)) (ec59007_1512_1_87 p (ec59007_1512_1_2401 p r c d (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 52) ec59007_1512_1_268 (ec59007_1512_1_1476 p r c d i) (Nat.add ec59007_1512_1_536 ec59007_1512_1_1097) (ec59007_1512_1_4318 p r c d) (ec59007_1512_1_4300 p r c) (Nat.mul (nat_lit 3) ec59007_1512_1_278) (Nat.mul (nat_lit 4) ec59007_1512_1_412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842
    (ec59007_1512_1_4349 p r c d i) (ec59007_1512_1_4313 p r c d) ec59007_1512_1_278 (nat_lit 3) (ec59007_1512_1_4335 p r c d i)) (ec59007_1512_1_4338 p r c d i (ec59007_1512_1_4308 p r c) ec59007_1512_1_412 (nat_lit 4) (ec59007_1512_1_4329 p r c d i ec59007_1512_1_110 (ec59007_1512_1_4308 p r c) (ec59007_1512_1_4321 p r c d i) (ec59007_1512_1_4343 p r c d i))) (nat_lit 0) ((by decide +kernel)) (ec59007_1512_1_4350 p r c d i ec59007_1512_1_536 ec59007_1512_1_1097 Bool.true Bool.true (ec59007_1512_1_4342 p r c d i (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) ec59007_1512_1_357 ec59007_1512_1_278 (ec59007_1512_1_4329 p r c d i ec59007_1512_1_29 (ec59007_1512_1_4294 p i) (ec59007_1512_1_4314 p r c d) (ec59007_1512_1_4353 p r c d i)) (ec59007_1512_1_4335 p r c d i) (ec59007_1512_1_4354 p r c d i h)) (ec59007_1512_1_4350 p r c d i ec59007_1512_1_764 ec59007_1512_1_623 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_4349 p r c d i) ec59007_1512_1_748 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1512_1_4349 p r c d i) (ec59007_1512_1_4313 p r c d) (ec59007_1512_1_4319 p r c d) ec59007_1512_1_281 ec59007_1512_1_633 (ec59007_1512_1_4329 p r c d i (nat_lit 1) (ec59007_1512_1_4313 p r c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec59007_1512_1_2126 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_1512_1_4349 p r c d i) (ec59007_1512_1_4308 p r c)
    (ec59007_1512_1_4287 p d) ec59007_1512_1_416 ec59007_1512_1_431 (ec59007_1512_1_4340 p r c d i ec59007_1512_1_110 (ec59007_1512_1_4308 p r c) (ec59007_1512_1_4321 p r c d i) (ec59007_1512_1_4343 p r c d i)) (ec59007_1512_1_4340 p r c d i ec59007_1512_1_169 (ec59007_1512_1_4287 p d) (ec59007_1512_1_4322 p r c d i) (ec59007_1512_1_4341 p r c d i))) (ec59007_1512_1_62 p (ec59007_1512_1_4311 r c d) (ec59007_1512_1_4312 r c d) (ec59007_1512_1_4313 p r c d) (ec59007_1512_1_4319 p r c d) (ec59007_1512_1_4316 p r c d) (ec59007_1512_1_60 p (ec59007_1512_1_4286 r c) (ec59007_1512_1_144 d) (ec59007_1512_1_4308 p r c) (ec59007_1512_1_4287 p d) (ec59007_1512_1_4303 p r c) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_1512_1_4287 p d))) (ec59007_1512_1_4296 r c d)))) (ec59007_1512_1_4342 p r c d i (ec59007_1512_1_4190 p d) (ec59007_1512_1_4294 p i) ec59007_1512_1_457 ec59007_1512_1_385 (ec59007_1512_1_4338 p r c d i (ec59007_1512_1_4287 p d) ec59007_1512_1_442 (nat_lit 4) (ec59007_1512_1_4329 p r c d i ec59007_1512_1_169 (ec59007_1512_1_4287 p d) (ec59007_1512_1_4322 p r c d i) (ec59007_1512_1_4341 p r c d i))) (ec59007_1512_1_4340 p r c d i ec59007_1512_1_29 (ec59007_1512_1_4294 p i) (ec59007_1512_1_4314 p r c d) (ec59007_1512_1_4353 p r c d i)) h_2)))))))) (ec59007_1512_1_4331 p r c d i ec59007_1512_1_1882 Bool.true (nat_lit 149) (ec59007_1512_1_3909 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_1512_1_4305 r c d) (ec59007_1512_1_4293 r c)
    (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1512_1_4305 r c d) (ec59007_1512_1_4293 r c)) (ec59007_1512_1_4315 p r c d) (ec59007_1512_1_4300 p r c) (ec59007_1512_1_53 p (ec59007_1512_1_4305 r c d) (ec59007_1512_1_4293 r c) (ec59007_1512_1_4315 p r c d) (ec59007_1512_1_4300 p r c) (ec59007_1512_1_60 p (ec59007_1512_1_4311 r c d) (ec59007_1512_1_480 r) (ec59007_1512_1_4313 p r c d) (ec59007_1512_1_4291 p r) (ec59007_1512_1_4316 p r c d) (ec59007_1512_1_82 p (ec59007_1512_1_451 r) (ec59007_1512_1_4285 p r) (ec59007_1512_1_4292 p r))) (ec59007_1512_1_4295 p r c) (ec59007_1512_1_87 p (ec59007_1512_1_2401 p r c d (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i)
    (Nat.add ec59007_1512_1_592 ec59007_1512_1_1247) (ec59007_1512_1_4300 p r c) (ec59007_1512_1_4315 p r c d) (Nat.mul (nat_lit 4) ec59007_1512_1_438) (Nat.add ec59007_1512_1_352 ec59007_1512_1_485) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1512_1_4347 p r c d i) (ec59007_1512_1_4308 p r c) ec59007_1512_1_438 (nat_lit 4) (ec59007_1512_1_4351 p r c d i ec59007_1512_1_84 (ec59007_1512_1_4308 p r c) (ec59007_1512_1_4333 p r c d i) (ec59007_1512_1_4324 p r c d i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_1512_1_4347 p r c d i) (ec59007_1512_1_4313 p r c d) (ec59007_1512_1_4291 p r) ec59007_1512_1_352 ec59007_1512_1_485 (ec59007_1512_1_4352 p r c d i (nat_lit 1) (ec59007_1512_1_4313 p r c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56)) (ec59007_1512_1_4346 p r c d i)) (ec59007_1512_1_4320 p r c d i (ec59007_1512_1_4285 p r) ec59007_1512_1_456 (nat_lit 4) (ec59007_1512_1_4352 p r c d i ec59007_1512_1_151 (ec59007_1512_1_4285 p r) (ec59007_1512_1_4325 p r c d i) (ec59007_1512_1_4334 p r c d i)))) (nat_lit 0) ((by decide +kernel)) (ec59007_1512_1_4332 p r c d i ec59007_1512_1_592 ec59007_1512_1_1247 Bool.true Bool.true (ec59007_1512_1_4336 p r c d i (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) ec59007_1512_1_398 ec59007_1512_1_377 (ec59007_1512_1_4352 p r c d i ec59007_1512_1_6 (ec59007_1512_1_4294 p i) (ec59007_1512_1_4317 p r c d) (ec59007_1512_1_4328 p r c d i)) (ec59007_1512_1_4351 p r c d i (nat_lit 1)
    (ec59007_1512_1_4313 p r c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56)) (ec59007_1512_1_4346 p r c d i)) (ec59007_1512_1_4354 p r c d i h)) (ec59007_1512_1_4332 p r c d i ec59007_1512_1_892 ec59007_1512_1_687 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_4347 p r c d i) ec59007_1512_1_878 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1512_1_4347 p r c d i) (ec59007_1512_1_4308 p r c) (ec59007_1512_1_4309 p r c) ec59007_1512_1_445 ec59007_1512_1_705 (ec59007_1512_1_4352 p r c d i ec59007_1512_1_84 (ec59007_1512_1_4308 p r c) (ec59007_1512_1_4333 p r c d i) (ec59007_1512_1_4324 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_1512_1_4347 p r c d i) (ec59007_1512_1_4285 p r) (ec59007_1512_1_4290 p c) ec59007_1512_1_469 ec59007_1512_1_494 (ec59007_1512_1_4351 p r c d i ec59007_1512_1_151 (ec59007_1512_1_4285 p r) (ec59007_1512_1_4325 p r c d i) (ec59007_1512_1_4334 p r c d i)) (ec59007_1512_1_4351 p r c d i ec59007_1512_1_243 (ec59007_1512_1_4290 p c) (ec59007_1512_1_4330 p r c d i) (ec59007_1512_1_4344 p r c d i))) (ec59007_1512_1_62 p (ec59007_1512_1_4286 r c) (ec59007_1512_1_550 r c) (ec59007_1512_1_4308 p r c) (ec59007_1512_1_4309 p r c) (ec59007_1512_1_4303 p r c) (ec59007_1512_1_60 p (ec59007_1512_1_451 r) (ec59007_1512_1_137 c) (ec59007_1512_1_4285 p r) (ec59007_1512_1_4290 p c) (ec59007_1512_1_4292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl'
    (ec59007_1512_1_4290 p c))) (ec59007_1512_1_530 r c)))) (ec59007_1512_1_4336 p r c d i (ec59007_1512_1_4083 p c) (ec59007_1512_1_4294 p i) ec59007_1512_1_510 ec59007_1512_1_409 (ec59007_1512_1_4320 p r c d i (ec59007_1512_1_4290 p c) ec59007_1512_1_486 (nat_lit 4) (ec59007_1512_1_4352 p r c d i ec59007_1512_1_243 (ec59007_1512_1_4290 p c) (ec59007_1512_1_4330 p r c d i) (ec59007_1512_1_4344 p r c d i))) (ec59007_1512_1_4351 p r c d i ec59007_1512_1_6 (ec59007_1512_1_4294 p i) (ec59007_1512_1_4317 p r c d) (ec59007_1512_1_4328 p r c d i)) h_1)))))))))))))))))) (ec59007_1512_1_4327 p r c d i ec59007_1512_1_1843 Bool.false (nat_lit 6553599) (ec59007_1512_1_3933 p r c d i (ec59007_1512_1_119 (ec59007_1512_1_451 r) (ec59007_1512_1_139 r) (ec59007_1512_1_2355 r) (ec59007_1512_1_3808 p r c d i (ec59007_1512_1_4077_q842 p r c d i (ec59007_1512_1_4069_q842 p r c d i (ec59007_1512_1_4348 p r c d i ec59007_1512_1_2153 ec59007_1512_1_2178 Bool.false Bool.true (ec59007_1512_1_4348 p r c d i ec59007_1512_1_2061 ec59007_1512_1_2036 Bool.false Bool.false (ec59007_1512_1_3756 p r c d i (ec59007_1512_1_4326 p r c d i ec59007_1512_1_1827 Bool.false (nat_lit 6553599) (ec59007_1512_1_3012 p r c d i (ec59007_1512_1_558_q842 p (ec59007_1512_1_87 p (ec59007_1512_1_2401 p r c d (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h)))))))) (ec59007_1512_1_4348 p r c d i ec59007_1512_1_1896 ec59007_1512_1_1747 Bool.false Bool.false (ec59007_1512_1_4326 p r c d i ec59007_1512_1_1891 Bool.false (nat_lit 6553599) (ec59007_1512_1_3853 p r c d i ((ec59007_1512_1_4306 p r c).2.2.2.2.2.2.2.2.2.2.1 ((ec59007_1512_1_4306 p r c).1 (ec59007_1512_1_87 p (ec59007_1512_1_2401 p r c d (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h)))) (ec59007_1512_1_4289 r c)))))
    (ec59007_1512_1_4326 p r c d i ec59007_1512_1_1737 Bool.false (nat_lit 6553599) (ec59007_1512_1_3528 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) lo (ec59007_1512_1_2367 p)))))) (ec59007_1512_1_4348 p r c d i ec59007_1512_1_2063 ec59007_1512_1_2086 Bool.true Bool.true (ec59007_1512_1_3580_q842 p r c d i (ec59007_1512_1_4326 p r c d i ec59007_1512_1_1762 Bool.true (nat_lit 6553599) (ec59007_1512_1_3416 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (ec59007_1512_1_4354 p r c d i h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) (ec59007_1512_1_2367 p) lo))))) (ec59007_1512_1_3890_q842 p r c d i (ec59007_1512_1_4348 p r c d i ec59007_1512_1_1885 ec59007_1512_1_1844 Bool.true Bool.false (ec59007_1512_1_4326 p r c d i ec59007_1512_1_1881 Bool.true (nat_lit 6553599) (ec59007_1512_1_3892 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt_q842 Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec59007_1512_1_4313 p r c d) (ec59007_1512_1_4308 p r c) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLt_q842 (ec59007_1512_1_40 p) (ec59007_1512_1_4311 r c d) (ec59007_1512_1_4288 r c) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1512_1_4308 p r c)) (ec59007_1512_1_4316 p r c d) (ec59007_1512_1_64 p (nat_lit 2) (ec59007_1512_1_4286 r c) (ec59007_1512_1_4308 p r c) (ec59007_1512_1_4303 p r c)) (ec59007_1512_1_87 p (ec59007_1512_1_2401 p r c d (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) (Nat.add ec59007_1512_1_676 ec59007_1512_1_551) (ec59007_1512_1_4311 r c d) (ec59007_1512_1_4288 r c) ec59007_1512_1_379 (Nat.mul (nat_lit 2) ec59007_1512_1_305) (ec59007_1512_1_4301 r c d) (ec59007_1512_1_4307 r c d (ec59007_1512_1_4286 r c) ec59007_1512_1_305 (nat_lit 2) (ec59007_1512_1_4298 r c d ec59007_1512_1_34 (ec59007_1512_1_4286 r c) (ec59007_1512_1_323 d) (ec59007_1512_1_4299 r c d))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_4297 r c d) ec59007_1512_1_676 ec59007_1512_1_551 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_4297 r c d) ec59007_1512_1_645 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1512_1_4297 r c d) (ec59007_1512_1_4311 r c d) (ec59007_1512_1_4312 r c d) ec59007_1512_1_358 ec59007_1512_1_491 (ec59007_1512_1_4298 r c d ec59007_1512_1_106 (ec59007_1512_1_4311 r c d) (ec59007_1512_1_754 r c d) (ec59007_1512_1_1271 r c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_1512_1_4297 r c d) (ec59007_1512_1_4286 r c) (ec59007_1512_1_144 d) ec59007_1512_1_316 ec59007_1512_1_241 (ec59007_1512_1_4302 r c d ec59007_1512_1_34 (ec59007_1512_1_4286 r c) (ec59007_1512_1_323 d)
    (ec59007_1512_1_4299 r c d)) (ec59007_1512_1_4302 r c d (nat_lit 1) (ec59007_1512_1_144 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec59007_1512_1_4304 r c d))) (ec59007_1512_1_4296 r c d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_4297 r c d) (ec59007_1512_1_205 d) (ec59007_1512_1_4311 r c d) ec59007_1512_1_285 ec59007_1512_1_379 (ec59007_1512_1_4307 r c d (ec59007_1512_1_144 d) ec59007_1512_1_260 (nat_lit 2) (ec59007_1512_1_4298 r c d (nat_lit 1) (ec59007_1512_1_144 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec59007_1512_1_4304 r c d))) (ec59007_1512_1_4301 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_1512_1_4311 r c d) (ec59007_1512_1_205 d) (ec59007_1512_1_2399 r c d (ec59007_1512_1_3755 p r c d i (ec59007_1512_1_4065_q842 p r c d hd i (ec59007_1512_1_4048_q842 p r c d i (ec59007_1512_1_4337 p r c d i ec59007_1512_1_2101 ec59007_1512_1_2103 Bool.false Bool.true (ec59007_1512_1_3663 p r c d i (ec59007_1512_1_4337 p r c d i ec59007_1512_1_1921 ec59007_1512_1_1677 Bool.false Bool.false (ec59007_1512_1_4339 p r c d i ec59007_1512_1_1918 Bool.false (nat_lit 6553599) (ec59007_1512_1_3022 p r c d i ((ec59007_1512_1_775 p r c d).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h))))) (ec59007_1512_1_4339 p r c d i ec59007_1512_1_1661 Bool.false (nat_lit 6553599) (ec59007_1512_1_2898 p r c d i (ec59007_1512_1_558_q842 p (ec59007_1512_1_87 p (ec59007_1512_1_2401 p r c d (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h))))))))) (ec59007_1512_1_4337 p r c d i ec59007_1512_1_2011 ec59007_1512_1_1926 Bool.false Bool.true (ec59007_1512_1_4337 p r c d i ec59007_1512_1_1583 ec59007_1512_1_1899 Bool.false Bool.false
    (ec59007_1512_1_4339 p r c d i ec59007_1512_1_1574 Bool.false (nat_lit 6553599) (ec59007_1512_1_3264 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) lo (ec59007_1512_1_2367 p)))) (ec59007_1512_1_3395_q842 p r c d i)) (ec59007_1512_1_4337 p r c d i ec59007_1512_1_1605 ec59007_1512_1_1484 Bool.true Bool.true (ec59007_1512_1_4339 p r c d i ec59007_1512_1_1594 Bool.true (nat_lit 6553599) (ec59007_1512_1_3178 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (ec59007_1512_1_4354 p r c d i h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) (ec59007_1512_1_2367 p) lo)))) (ec59007_1512_1_3776_q842 p r c d i)))))))))))))))) (ec59007_1512_1_4326 p r c d i ec59007_1512_1_1841 Bool.false (nat_lit 6553599) (ec59007_1512_1_3934 p r c d i (ec59007_1512_1_119 (ec59007_1512_1_4286 r c) (ec59007_1512_1_451 r) (ec59007_1512_1_4289 r c) (ec59007_1512_1_3861 p r c d i (ec59007_1512_1_4073_q842 p r c d i (ec59007_1512_1_4071_q842 p r c d i (ec59007_1512_1_4323 p r c d i ec59007_1512_1_2158 ec59007_1512_1_2165 Bool.false Bool.true (ec59007_1512_1_4323 p r c d i ec59007_1512_1_2049 ec59007_1512_1_2059 Bool.false Bool.false (ec59007_1512_1_4323 p r c d i ec59007_1512_1_1834 ec59007_1512_1_1901 Bool.false Bool.false (ec59007_1512_1_4331 p r c d i ec59007_1512_1_1821 Bool.false
    (nat_lit 6553599) (ec59007_1512_1_3085 p r c d i (ec59007_1512_1_558_q842 p (ec59007_1512_1_87 p (ec59007_1512_1_2401 p r c d (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h))))))) (ec59007_1512_1_4331 p r c d i ec59007_1512_1_1898 Bool.false (nat_lit 6553599) (ec59007_1512_1_3854 p r c d i ((ec59007_1512_1_4306 p r c).2.2.2.2.2.2.2.2.2.2.1 ((ec59007_1512_1_4306 p r c).1 (ec59007_1512_1_87 p (ec59007_1512_1_2401 p r c d (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842
    (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h)))) (ec59007_1512_1_4289 r c)))))) (ec59007_1512_1_4323 p r c d i ec59007_1512_1_1735 ec59007_1512_1_1950 Bool.false Bool.false (ec59007_1512_1_4331 p r c d i ec59007_1512_1_1716 Bool.false (nat_lit 6553599) (ec59007_1512_1_3604 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) lo (ec59007_1512_1_2367 p)))) (ec59007_1512_1_3632_q842 p r c d i))) (ec59007_1512_1_4323 p r c d i ec59007_1512_1_1968 ec59007_1512_1_2097 Bool.true Bool.true (ec59007_1512_1_4323 p r c d i ec59007_1512_1_1763 ec59007_1512_1_1561 Bool.true Bool.true (ec59007_1512_1_4331 p r c d i ec59007_1512_1_1750 Bool.true (nat_lit 6553599) (ec59007_1512_1_3481 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (ec59007_1512_1_4354 p r c d i h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) (ec59007_1512_1_2367 p) lo)))) (ec59007_1512_1_3899_q842 p r c d i)) (ec59007_1512_1_4323 p r c d i ec59007_1512_1_1887 ec59007_1512_1_2022 Bool.true Bool.true (ec59007_1512_1_4331 p r c d i ec59007_1512_1_1884 Bool.true
    (nat_lit 6553599) (ec59007_1512_1_3897 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt_q842 Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec59007_1512_1_4313 p r c d) (ec59007_1512_1_4308 p r c) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLt_q842 (ec59007_1512_1_40 p) (ec59007_1512_1_4311 r c d) (ec59007_1512_1_4288 r c) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1512_1_4308 p r c)) (ec59007_1512_1_4316 p r c d) (ec59007_1512_1_64 p (nat_lit 2) (ec59007_1512_1_4286 r c) (ec59007_1512_1_4308 p r c) (ec59007_1512_1_4303 p r c)) (ec59007_1512_1_87 p (ec59007_1512_1_2401 p r c d (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 24) ec59007_1512_1_184 (ec59007_1512_1_1195 r c d) (Nat.add ec59007_1512_1_676 ec59007_1512_1_551) (ec59007_1512_1_4311 r c d) (ec59007_1512_1_4288 r c) ec59007_1512_1_379 (Nat.mul (nat_lit 2) ec59007_1512_1_305) (ec59007_1512_1_4301 r c d) (ec59007_1512_1_4307 r c d (ec59007_1512_1_4286 r c) ec59007_1512_1_305 (nat_lit 2) (ec59007_1512_1_4298 r c d ec59007_1512_1_34 (ec59007_1512_1_4286 r c) (ec59007_1512_1_323 d) (ec59007_1512_1_4299 r c d))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_4297 r c d) ec59007_1512_1_676 ec59007_1512_1_551 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_4297 r c d) ec59007_1512_1_645 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1512_1_4297 r c d)
    (ec59007_1512_1_4311 r c d) (ec59007_1512_1_4312 r c d) ec59007_1512_1_358 ec59007_1512_1_491 (ec59007_1512_1_4298 r c d ec59007_1512_1_106 (ec59007_1512_1_4311 r c d) (ec59007_1512_1_754 r c d) (ec59007_1512_1_1271 r c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_1512_1_4297 r c d) (ec59007_1512_1_4286 r c) (ec59007_1512_1_144 d) ec59007_1512_1_316 ec59007_1512_1_241 (ec59007_1512_1_4302 r c d ec59007_1512_1_34 (ec59007_1512_1_4286 r c) (ec59007_1512_1_323 d) (ec59007_1512_1_4299 r c d)) (ec59007_1512_1_4302 r c d (nat_lit 1) (ec59007_1512_1_144 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec59007_1512_1_4304 r c d))) (ec59007_1512_1_4296 r c d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_4297 r c d) (ec59007_1512_1_205 d) (ec59007_1512_1_4311 r c d) ec59007_1512_1_285 ec59007_1512_1_379 (ec59007_1512_1_4307 r c d (ec59007_1512_1_144 d) ec59007_1512_1_260 (nat_lit 2) (ec59007_1512_1_4298 r c d (nat_lit 1) (ec59007_1512_1_144 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec59007_1512_1_4304 r c d))) (ec59007_1512_1_4301 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_1512_1_4311 r c d) (ec59007_1512_1_205 d) (ec59007_1512_1_2399 r c d (ec59007_1512_1_3755 p r c d i (ec59007_1512_1_4065_q842 p r c d hd i (ec59007_1512_1_4048_q842 p r c d i (ec59007_1512_1_4337 p r c d i ec59007_1512_1_2101 ec59007_1512_1_2103 Bool.false Bool.true (ec59007_1512_1_3663 p r c d i
    (ec59007_1512_1_4337 p r c d i ec59007_1512_1_1921 ec59007_1512_1_1677 Bool.false Bool.false (ec59007_1512_1_4339 p r c d i ec59007_1512_1_1918 Bool.false (nat_lit 6553599) (ec59007_1512_1_3022 p r c d i ((ec59007_1512_1_775 p r c d).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h))))) (ec59007_1512_1_4339 p r c d i ec59007_1512_1_1661 Bool.false (nat_lit 6553599) (ec59007_1512_1_2898 p r c d i (ec59007_1512_1_558_q842 p (ec59007_1512_1_87 p (ec59007_1512_1_2401 p r c d (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842
    (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h))))))))) (ec59007_1512_1_4337 p r c d i ec59007_1512_1_2011 ec59007_1512_1_1926 Bool.false Bool.true (ec59007_1512_1_4337 p r c d i ec59007_1512_1_1583 ec59007_1512_1_1899 Bool.false Bool.false (ec59007_1512_1_4339 p r c d i ec59007_1512_1_1574 Bool.false (nat_lit 6553599) (ec59007_1512_1_3264 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) lo (ec59007_1512_1_2367 p)))) (ec59007_1512_1_3395_q842 p r c d i)) (ec59007_1512_1_4337 p r c d i ec59007_1512_1_1605 ec59007_1512_1_1484 Bool.true Bool.true (ec59007_1512_1_4339 p r c d i ec59007_1512_1_1594 Bool.true (nat_lit 6553599) (ec59007_1512_1_3178 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (ec59007_1512_1_4354 p r c d i h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) (ec59007_1512_1_2367 p) lo)))) (ec59007_1512_1_3776_q842 p r c d i)))))))))))))))) (ec59007_1512_1_4323 p r c d i ec59007_1512_1_1690 ec59007_1512_1_1886 Bool.true Bool.true (ec59007_1512_1_4331 p r c d i ec59007_1512_1_1684 Bool.true
    (nat_lit 49) (ec59007_1512_1_3684 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_1512_1_4293 r c) (ec59007_1512_1_4310 r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1512_1_4293 r c) (ec59007_1512_1_4310 r c d)) (ec59007_1512_1_4300 p r c) (ec59007_1512_1_4318 p r c d) (ec59007_1512_1_53 p (ec59007_1512_1_4293 r c) (ec59007_1512_1_4310 r c d) (ec59007_1512_1_4300 p r c) (ec59007_1512_1_4318 p r c d) (ec59007_1512_1_4295 p r c) (ec59007_1512_1_64 p (nat_lit 3) (ec59007_1512_1_4311 r c d) (ec59007_1512_1_4313 p r c d) (ec59007_1512_1_4316 p r c d)) (ec59007_1512_1_87 p (ec59007_1512_1_2401 p r c d (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 52) ec59007_1512_1_268
    (ec59007_1512_1_1476 p r c d i) (Nat.add ec59007_1512_1_536 ec59007_1512_1_1097) (ec59007_1512_1_4318 p r c d) (ec59007_1512_1_4300 p r c) (Nat.mul (nat_lit 3) ec59007_1512_1_278) (Nat.mul (nat_lit 4) ec59007_1512_1_412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1512_1_4349 p r c d i) (ec59007_1512_1_4313 p r c d) ec59007_1512_1_278 (nat_lit 3) (ec59007_1512_1_4335 p r c d i)) (ec59007_1512_1_4338 p r c d i (ec59007_1512_1_4308 p r c) ec59007_1512_1_412 (nat_lit 4) (ec59007_1512_1_4329 p r c d i ec59007_1512_1_110 (ec59007_1512_1_4308 p r c) (ec59007_1512_1_4321 p r c d i) (ec59007_1512_1_4343 p r c d i))) (nat_lit 0) ((by decide +kernel)) (ec59007_1512_1_4350 p r c d i ec59007_1512_1_536 ec59007_1512_1_1097 Bool.true Bool.true (ec59007_1512_1_4342 p r c d i (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) ec59007_1512_1_357 ec59007_1512_1_278 (ec59007_1512_1_4329 p r c d i ec59007_1512_1_29 (ec59007_1512_1_4294 p i) (ec59007_1512_1_4314 p r c d) (ec59007_1512_1_4353 p r c d i)) (ec59007_1512_1_4335 p r c d i) (ec59007_1512_1_4354 p r c d i h)) (ec59007_1512_1_4350 p r c d i ec59007_1512_1_764 ec59007_1512_1_623 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_4349 p r c d i) ec59007_1512_1_748 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1512_1_4349 p r c d i) (ec59007_1512_1_4313 p r c d) (ec59007_1512_1_4319 p r c d) ec59007_1512_1_281 ec59007_1512_1_633
    (ec59007_1512_1_4329 p r c d i (nat_lit 1) (ec59007_1512_1_4313 p r c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec59007_1512_1_2126 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_1512_1_4349 p r c d i) (ec59007_1512_1_4308 p r c) (ec59007_1512_1_4287 p d) ec59007_1512_1_416 ec59007_1512_1_431 (ec59007_1512_1_4340 p r c d i ec59007_1512_1_110 (ec59007_1512_1_4308 p r c) (ec59007_1512_1_4321 p r c d i) (ec59007_1512_1_4343 p r c d i)) (ec59007_1512_1_4340 p r c d i ec59007_1512_1_169 (ec59007_1512_1_4287 p d) (ec59007_1512_1_4322 p r c d i) (ec59007_1512_1_4341 p r c d i))) (ec59007_1512_1_62 p (ec59007_1512_1_4311 r c d) (ec59007_1512_1_4312 r c d) (ec59007_1512_1_4313 p r c d) (ec59007_1512_1_4319 p r c d) (ec59007_1512_1_4316 p r c d) (ec59007_1512_1_60 p (ec59007_1512_1_4286 r c) (ec59007_1512_1_144 d) (ec59007_1512_1_4308 p r c) (ec59007_1512_1_4287 p d) (ec59007_1512_1_4303 p r c) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_1512_1_4287 p d))) (ec59007_1512_1_4296 r c d)))) (ec59007_1512_1_4342 p r c d i (ec59007_1512_1_4190 p d) (ec59007_1512_1_4294 p i) ec59007_1512_1_457 ec59007_1512_1_385 (ec59007_1512_1_4338 p r c d i (ec59007_1512_1_4287 p d) ec59007_1512_1_442 (nat_lit 4) (ec59007_1512_1_4329 p r c d i ec59007_1512_1_169 (ec59007_1512_1_4287 p d) (ec59007_1512_1_4322 p r c d i) (ec59007_1512_1_4341 p r c d i))) (ec59007_1512_1_4340 p r c d i ec59007_1512_1_29 (ec59007_1512_1_4294 p i)
    (ec59007_1512_1_4314 p r c d) (ec59007_1512_1_4353 p r c d i)) h_2)))))))) (ec59007_1512_1_4331 p r c d i ec59007_1512_1_1882 Bool.true (nat_lit 149) (ec59007_1512_1_3909 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_1512_1_4305 r c d) (ec59007_1512_1_4293 r c) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1512_1_4305 r c d) (ec59007_1512_1_4293 r c)) (ec59007_1512_1_4315 p r c d) (ec59007_1512_1_4300 p r c) (ec59007_1512_1_53 p (ec59007_1512_1_4305 r c d) (ec59007_1512_1_4293 r c) (ec59007_1512_1_4315 p r c d) (ec59007_1512_1_4300 p r c) (ec59007_1512_1_60 p (ec59007_1512_1_4311 r c d) (ec59007_1512_1_480 r) (ec59007_1512_1_4313 p r c d) (ec59007_1512_1_4291 p r) (ec59007_1512_1_4316 p r c d) (ec59007_1512_1_82 p (ec59007_1512_1_451 r) (ec59007_1512_1_4285 p r) (ec59007_1512_1_4292 p r))) (ec59007_1512_1_4295 p r c) (ec59007_1512_1_87 p (ec59007_1512_1_2401 p r c d (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_4294 p i) (ec59007_1512_1_4313 p r c d) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_616 p) (ec59007_1512_1_4294 p i) ((ec59007_1512_1_578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec59007_1512_1_343 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_801 p)))) lo) (ec59007_1512_1_4354 p r c d i h))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 56) ec59007_1512_1_303 (ec59007_1512_1_1581 p r c d i) (Nat.add ec59007_1512_1_592 ec59007_1512_1_1247) (ec59007_1512_1_4300 p r c) (ec59007_1512_1_4315 p r c d) (Nat.mul (nat_lit 4) ec59007_1512_1_438) (Nat.add ec59007_1512_1_352 ec59007_1512_1_485) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1512_1_4347 p r c d i) (ec59007_1512_1_4308 p r c) ec59007_1512_1_438 (nat_lit 4) (ec59007_1512_1_4351 p r c d i ec59007_1512_1_84 (ec59007_1512_1_4308 p r c) (ec59007_1512_1_4333 p r c d i) (ec59007_1512_1_4324 p r c d i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_1512_1_4347 p r c d i) (ec59007_1512_1_4313 p r c d) (ec59007_1512_1_4291 p r) ec59007_1512_1_352 ec59007_1512_1_485 (ec59007_1512_1_4352 p r c d i (nat_lit 1) (ec59007_1512_1_4313 p r c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56)) (ec59007_1512_1_4346 p r c d i)) (ec59007_1512_1_4320 p r c d i (ec59007_1512_1_4285 p r) ec59007_1512_1_456 (nat_lit 4) (ec59007_1512_1_4352 p r c d i ec59007_1512_1_151 (ec59007_1512_1_4285 p r) (ec59007_1512_1_4325 p r c d i) (ec59007_1512_1_4334 p r c d i)))) (nat_lit 0) ((by decide +kernel)) (ec59007_1512_1_4332 p r c d i ec59007_1512_1_592 ec59007_1512_1_1247 Bool.true Bool.true (ec59007_1512_1_4336 p r c d i (ec59007_1512_1_4294 p i)
    (ec59007_1512_1_4313 p r c d) ec59007_1512_1_398 ec59007_1512_1_377 (ec59007_1512_1_4352 p r c d i ec59007_1512_1_6 (ec59007_1512_1_4294 p i) (ec59007_1512_1_4317 p r c d) (ec59007_1512_1_4328 p r c d i)) (ec59007_1512_1_4351 p r c d i (nat_lit 1) (ec59007_1512_1_4313 p r c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56)) (ec59007_1512_1_4346 p r c d i)) (ec59007_1512_1_4354 p r c d i h)) (ec59007_1512_1_4332 p r c d i ec59007_1512_1_892 ec59007_1512_1_687 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_4347 p r c d i) ec59007_1512_1_878 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1512_1_4347 p r c d i) (ec59007_1512_1_4308 p r c) (ec59007_1512_1_4309 p r c) ec59007_1512_1_445 ec59007_1512_1_705 (ec59007_1512_1_4352 p r c d i ec59007_1512_1_84 (ec59007_1512_1_4308 p r c) (ec59007_1512_1_4333 p r c d i) (ec59007_1512_1_4324 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_1512_1_4347 p r c d i) (ec59007_1512_1_4285 p r) (ec59007_1512_1_4290 p c) ec59007_1512_1_469 ec59007_1512_1_494 (ec59007_1512_1_4351 p r c d i ec59007_1512_1_151 (ec59007_1512_1_4285 p r) (ec59007_1512_1_4325 p r c d i) (ec59007_1512_1_4334 p r c d i)) (ec59007_1512_1_4351 p r c d i ec59007_1512_1_243 (ec59007_1512_1_4290 p c) (ec59007_1512_1_4330 p r c d i) (ec59007_1512_1_4344 p r c d i))) (ec59007_1512_1_62 p (ec59007_1512_1_4286 r c) (ec59007_1512_1_550 r c) (ec59007_1512_1_4308 p r c)
    (ec59007_1512_1_4309 p r c) (ec59007_1512_1_4303 p r c) (ec59007_1512_1_60 p (ec59007_1512_1_451 r) (ec59007_1512_1_137 c) (ec59007_1512_1_4285 p r) (ec59007_1512_1_4290 p c) (ec59007_1512_1_4292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_1512_1_4290 p c))) (ec59007_1512_1_530 r c)))) (ec59007_1512_1_4336 p r c d i (ec59007_1512_1_4083 p c) (ec59007_1512_1_4294 p i) ec59007_1512_1_510 ec59007_1512_1_409 (ec59007_1512_1_4320 p r c d i (ec59007_1512_1_4290 p c) ec59007_1512_1_486 (nat_lit 4) (ec59007_1512_1_4352 p r c d i ec59007_1512_1_243 (ec59007_1512_1_4290 p c) (ec59007_1512_1_4330 p r c d i) (ec59007_1512_1_4344 p r c d i))) (ec59007_1512_1_4351 p r c d i ec59007_1512_1_6 (ec59007_1512_1_4294 p i) (ec59007_1512_1_4317 p r c d) (ec59007_1512_1_4328 p r c d i)) h_1)))))))))))))))))))))))))))))))))) ((by decide +kernel)))

open OAI.NumberTheory.Transcendence.Tensor

end OAI.NumberTheory.ABC.Effective.Price
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Price.tall_height_q842_oai := @OAI.NumberTheory.ABC.Effective.Price.tall_height_q842_oai
