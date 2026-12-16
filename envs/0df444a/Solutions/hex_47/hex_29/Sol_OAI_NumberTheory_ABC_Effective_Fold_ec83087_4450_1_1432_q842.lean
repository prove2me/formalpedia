-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_1432_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:36:00.040423+00:00
-- url     : https://prove2.me/submissions/ec0a6938-3ceb-4f06-8522-90373515097c

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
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
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_c5.hex_6e.Def_OAIQ842AE008
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_62.hex_a0.Thm_OAI_NumberTheory_ABC_Transport_Box_card_bound_q842
import Theorems.hex_8c.hex_cf.Thm_OAI_NumberTheory_ABC_Transport_BoxAux_Scales_of_ge_q842
import Theorems.hex_ce.hex_bc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt_q842
import Theorems.hex_ab.hex_71.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natNLe_q842
import Theorems.hex_e8.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_q842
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
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_72.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_de.hex_35.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_97.hex_6c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_le_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_77.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_CongruenceBridge
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruence bridge for padded masks

For small masks `x` and `y` congruent modulo `ℓ^s`, write `x⁻¹ * y`
as a word with small shifts divisible by `ℓ` as in `IntegralWord`.
Each letter gives a Hermite move on a repeated box whose matrix
reduces to the identity. Conjugation by `IdTrip.rematch` removes the
node offsets and lets us compose the repairs using bounds on
individual shifts alone. This gives the padded version of the
congruence bridge in §9.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open scoped Pointwise
open Real (log)
open BoxAux Hermite

/-! ## Batching and composition -/

/-! ## The padded list -/

section

variable {p : Params} {L : ℝ} {m ν : ℕ}

private theorem ec83087_3436_1_8 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2.1

private theorem ec83087_3436_1_30 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3436_1_15 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_3436_1_15 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3436_1_15 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_3436_1_15 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_3436_1_15 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3436_1_15 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3436_1_15 p) → @LE.le Real Real.instLE (ec83087_3436_1_15 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_3436_1_15 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_3436_1_15 p)

private theorem ec83087_3436_1_43 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_3436_1_16)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_3436_1_16)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_3436_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_3436_1_16) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_3436_1_16 ((by decide +kernel))).2

private theorem ec83087_3436_1_59 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_3436_1_56 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_3436_1_56 p))) (ec83087_3436_1_56 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_3436_1_56 p)

private theorem ec83087_3436_1_61 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_3436_1_58 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_3436_1_58 p))) (ec83087_3436_1_58 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_3436_1_58 p)

private theorem ec83087_3436_1_64 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_3436_1_58 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_3436_1_61 p).1

private theorem ec83087_3436_1_73 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec83087_3436_1_52 ec83087_3436_1_22) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec83087_3436_1_22) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec83087_3436_1_22) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec83087_3436_1_52 ec83087_3436_1_22 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec83087_3436_1_115 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_3436_1_20 ec83087_3436_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_3436_1_20 ec83087_3436_1_103) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_20 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec83087_3436_1_20 ec83087_3436_1_103

private theorem ec83087_3436_1_116 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_3436_1_20 ec83087_3436_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_3436_1_20 ec83087_3436_1_103) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_20 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec83087_3436_1_20 ec83087_3436_1_103

private theorem ec83087_3436_1_117 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_3436_1_20 ec83087_3436_1_103 ec83087_3436_1_20 ec83087_3436_1_103 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec83087_3436_1_20 ec83087_3436_1_103

private theorem ec83087_3436_1_129 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_3436_1_16) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_3436_1_43 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_3436_1_60 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_3436_1_64 p) (ec83087_3436_1_8 p))

private theorem ec83087_3436_1_186 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_3436_1_20 ec83087_3436_1_103 ec83087_3436_1_2 ec83087_3436_1_39 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec83087_3436_1_20 ec83087_3436_1_103 ec83087_3436_1_2 ec83087_3436_1_77 ec83087_3436_1_39 ec83087_3436_1_117

private theorem ec83087_3436_1_217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)

private theorem ec83087_3436_1_218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)

private theorem ec83087_3436_1_219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)

private theorem ec83087_3436_1_220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_80 (ec83087_3436_1_215 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)

private theorem ec83087_3436_1_221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_222 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_224 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_225 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_226 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_228 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_78 (ec83087_3436_1_213 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_78 (ec83087_3436_1_11 p) (ec83087_3436_1_213 p L) (ec83087_3436_1_220 p L)

private theorem ec83087_3436_1_233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_76 (ec83087_3436_1_211 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_76 (ec83087_3436_1_58 p) (ec83087_3436_1_211 p L) (ec83087_3436_1_232 p L)

private theorem ec83087_3436_1_234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_75 (ec83087_3436_1_209 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_75 ec83087_3436_1_79 (ec83087_3436_1_209 p L) (ec83087_3436_1_233 p L)

private theorem ec83087_3436_1_235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_74 (ec83087_3436_1_207 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_74 (ec83087_3436_1_70 p) (ec83087_3436_1_207 p L) (ec83087_3436_1_234 p L)

private theorem ec83087_3436_1_236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_72 (ec83087_3436_1_206 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_72 (ec83087_3436_1_56 p) (ec83087_3436_1_206 p L) (ec83087_3436_1_235 p L)

private theorem ec83087_3436_1_237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_71 (ec83087_3436_1_202 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_71 (ec83087_3436_1_69 p) (ec83087_3436_1_202 p L) (ec83087_3436_1_236 p L)

private theorem ec83087_3436_1_238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_68 (ec83087_3436_1_201 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_68 (ec83087_3436_1_27 p) (ec83087_3436_1_201 p L) (ec83087_3436_1_237 p L)

private theorem ec83087_3436_1_239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.mul (Nat.succ (nat_lit 6399)) ec83087_3436_1_179) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_226 p L ec83087_3436_1_179 Bool.false (nat_lit 6399) (ec83087_3436_1_222 p L (ec83087_3436_1_70 p) (ec83087_3436_1_11 p) ec83087_3436_1_135 ec83087_3436_1_142 (ec83087_3436_1_219 p L ec83087_3436_1_74 (ec83087_3436_1_70 p) (ec83087_3436_1_207 p L) (ec83087_3436_1_234 p L)) (ec83087_3436_1_217 p L ec83087_3436_1_78 (ec83087_3436_1_11 p) (ec83087_3436_1_213 p L) (ec83087_3436_1_220 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_3436_1_60 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_3436_1_8 p) (ec83087_3436_1_64 p)))

private theorem ec83087_3436_1_240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_3436_1_27 p))) (Nat.mul (nat_lit 10000) ec83087_3436_1_127) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_223 p L (ec83087_3436_1_27 p) ec83087_3436_1_127 (nat_lit 10000) (ec83087_3436_1_219 p L ec83087_3436_1_68 (ec83087_3436_1_27 p) (ec83087_3436_1_201 p L) (ec83087_3436_1_237 p L))

private theorem ec83087_3436_1_241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (ec83087_3436_1_66 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_63 (ec83087_3436_1_66 p) (ec83087_3436_1_197 p L) (ec83087_3436_1_238 p L)

private theorem ec83087_3436_1_242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_63 (ec83087_3436_1_197 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_63 (ec83087_3436_1_66 p) (ec83087_3436_1_197 p L) (ec83087_3436_1_238 p L)

private theorem ec83087_3436_1_243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3436_1_66 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_63 (ec83087_3436_1_66 p) (ec83087_3436_1_197 p L) (ec83087_3436_1_238 p L)

private theorem ec83087_3436_1_244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3436_1_70 p) (ec83087_3436_1_58 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_140 ec83087_3436_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_221 p L (ec83087_3436_1_58 p) (ec83087_3436_1_70 p) ec83087_3436_1_140 ec83087_3436_1_136 (ec83087_3436_1_219 p L ec83087_3436_1_76 (ec83087_3436_1_58 p) (ec83087_3436_1_211 p L) (ec83087_3436_1_232 p L)) (ec83087_3436_1_217 p L ec83087_3436_1_74 (ec83087_3436_1_70 p) (ec83087_3436_1_207 p L) (ec83087_3436_1_234 p L))

private theorem ec83087_3436_1_245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_140 ec83087_3436_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_244 p L (ec83087_3436_1_61 p).2

private theorem ec83087_3436_1_246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (ec83087_3436_1_66 p) ec83087_3436_1_123 → @Eq Real (ec83087_3436_1_66 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_3436_1_27 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_132 ec83087_3436_1_123) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_221 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_3436_1_27 p)) (ec83087_3436_1_66 p) ec83087_3436_1_132 ec83087_3436_1_123 (ec83087_3436_1_240 p L)

private theorem ec83087_3436_1_247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3436_1_66 p))) (Nat.mul (nat_lit 65536) ec83087_3436_1_124) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_223 p L (ec83087_3436_1_66 p) ec83087_3436_1_124 (nat_lit 65536) (ec83087_3436_1_243 p L)

private theorem ec83087_3436_1_248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.mul (Nat.succ (nat_lit 6399)) ec83087_3436_1_178) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_226 p L ec83087_3436_1_178 Bool.false (nat_lit 6399) (ec83087_3436_1_245 p L)

private theorem ec83087_3436_1_249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_55 (ec83087_3436_1_192 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_55 (ec83087_3436_1_67 p) (ec83087_3436_1_192 p L) (ec83087_3436_1_242 p L)

private theorem ec83087_3436_1_250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3436_1_67 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_55) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_55 (ec83087_3436_1_67 p) (ec83087_3436_1_192 p L) (ec83087_3436_1_242 p L)

private theorem ec83087_3436_1_251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (ec83087_3436_1_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_55) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_55 (ec83087_3436_1_67 p) (ec83087_3436_1_192 p L) (ec83087_3436_1_242 p L)

private theorem ec83087_3436_1_252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3436_1_58 p) ec83087_3436_1_33) ec83087_3436_1_161 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3436_1_66 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3436_1_58 p) ec83087_3436_1_33) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_128 ec83087_3436_1_161) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_228 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3436_1_66 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3436_1_58 p) ec83087_3436_1_33) ec83087_3436_1_128 ec83087_3436_1_161 (ec83087_3436_1_247 p L)

private theorem ec83087_3436_1_253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3436_1_67 p))) (Nat.mul (nat_lit 65536) ec83087_3436_1_120) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_223 p L (ec83087_3436_1_67 p) ec83087_3436_1_120 (nat_lit 65536) (ec83087_3436_1_250 p L)

private theorem ec83087_3436_1_254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (ec83087_3436_1_31 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_51) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_51 (ec83087_3436_1_31 p) (ec83087_3436_1_191 p L) (ec83087_3436_1_249 p L)

private theorem ec83087_3436_1_255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_51 (ec83087_3436_1_191 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_51 (ec83087_3436_1_31 p) (ec83087_3436_1_191 p L) (ec83087_3436_1_249 p L)

private theorem ec83087_3436_1_256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3436_1_31 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_51) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_51 (ec83087_3436_1_31 p) (ec83087_3436_1_191 p L) (ec83087_3436_1_249 p L)

private theorem ec83087_3436_1_257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_3436_1_31 p))) (Nat.mul (nat_lit 300) ec83087_3436_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_223 p L (ec83087_3436_1_31 p) ec83087_3436_1_113 (nat_lit 300) (ec83087_3436_1_256 p L)

private theorem ec83087_3436_1_258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_3436_1_31 p)) (Nat.mul (nat_lit 4) ec83087_3436_1_112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_227 p L (ec83087_3436_1_31 p) ec83087_3436_1_112 (nat_lit 4) (ec83087_3436_1_254 p L)

private theorem ec83087_3436_1_259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3436_1_56 p) ec83087_3436_1_33) ec83087_3436_1_160 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3436_1_67 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3436_1_56 p) ec83087_3436_1_33) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_125 ec83087_3436_1_160) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_228 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3436_1_67 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3436_1_56 p) ec83087_3436_1_33) ec83087_3436_1_125 ec83087_3436_1_160 (ec83087_3436_1_253 p L)

private theorem ec83087_3436_1_260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_46 (ec83087_3436_1_180 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_46 (ec83087_3436_1_65 p) (ec83087_3436_1_180 p L) (ec83087_3436_1_255 p L)

private theorem ec83087_3436_1_261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (ec83087_3436_1_65 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_46) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_46 (ec83087_3436_1_65 p) (ec83087_3436_1_180 p L) (ec83087_3436_1_255 p L)

private theorem ec83087_3436_1_262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3436_1_65 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_46) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_46 (ec83087_3436_1_65 p) (ec83087_3436_1_180 p L) (ec83087_3436_1_255 p L)

private theorem ec83087_3436_1_263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (ec83087_3436_1_67 p) ec83087_3436_1_122 → @Eq Real (ec83087_3436_1_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_3436_1_31 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_119 ec83087_3436_1_122) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_221 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_3436_1_31 p)) (ec83087_3436_1_67 p) ec83087_3436_1_119 ec83087_3436_1_122 (ec83087_3436_1_257 p L)

private theorem ec83087_3436_1_264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_45 (ec83087_3436_1_159 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_45 (ec83087_3436_1_54 p) (ec83087_3436_1_159 L) (ec83087_3436_1_260 p L)

private theorem ec83087_3436_1_265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (ec83087_3436_1_54 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_45) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_45 (ec83087_3436_1_54 p) (ec83087_3436_1_159 L) (ec83087_3436_1_260 p L)

private theorem ec83087_3436_1_266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3436_1_54 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_45) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_45 (ec83087_3436_1_54 p) (ec83087_3436_1_159 L) (ec83087_3436_1_260 p L)

private theorem ec83087_3436_1_267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_3436_1_31 p)) ec83087_3436_1_121 → @Eq Real (ec83087_3436_1_65 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_3436_1_31 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_110 ec83087_3436_1_121) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_3436_1_216 p L) (ec83087_3436_1_65 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_3436_1_31 p)) ec83087_3436_1_110 ec83087_3436_1_121 (ec83087_3436_1_262 p L)

private theorem ec83087_3436_1_268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_44 ec83087_3436_1_10 (ec83087_3436_1_146 L) (ec83087_3436_1_264 p L)

private theorem ec83087_3436_1_269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_44 (ec83087_3436_1_146 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_44 ec83087_3436_1_10 (ec83087_3436_1_146 L) (ec83087_3436_1_264 p L)

private theorem ec83087_3436_1_270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) ec83087_3436_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_44 ec83087_3436_1_10 (ec83087_3436_1_146 L) (ec83087_3436_1_264 p L)

private theorem ec83087_3436_1_271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (ec83087_3436_1_3 L) ec83087_3436_1_88 → @LE.le Real Real.instLE (ec83087_3436_1_54 p) (ec83087_3436_1_3 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_109 ec83087_3436_1_88) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_222 p L (ec83087_3436_1_54 p) (ec83087_3436_1_3 L) ec83087_3436_1_109 ec83087_3436_1_88 (ec83087_3436_1_266 p L)

private theorem ec83087_3436_1_272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) (Nat.mul (nat_lit 256) ec83087_3436_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_227 p L ec83087_3436_1_10 ec83087_3436_1_105 (nat_lit 256) (ec83087_3436_1_270 p L)

private theorem ec83087_3436_1_273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_10)) (Nat.mul (nat_lit 10) ec83087_3436_1_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_223 p L ec83087_3436_1_10 ec83087_3436_1_104 (nat_lit 10) (ec83087_3436_1_268 p L)

private theorem ec83087_3436_1_274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_38 (ec83087_3436_1_141 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_38 ec83087_3436_1_9 (ec83087_3436_1_141 L) (ec83087_3436_1_269 p L)

private theorem ec83087_3436_1_275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_38) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_38 ec83087_3436_1_9 (ec83087_3436_1_141 L) (ec83087_3436_1_269 p L)

private theorem ec83087_3436_1_276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) ec83087_3436_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_38) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_38 ec83087_3436_1_9 (ec83087_3436_1_141 L) (ec83087_3436_1_269 p L)

private theorem ec83087_3436_1_277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3436_1_69 p) (ec83087_3436_1_56 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_133 ec83087_3436_1_130) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_221 p L (ec83087_3436_1_56 p) (ec83087_3436_1_69 p) ec83087_3436_1_133 ec83087_3436_1_130 (ec83087_3436_1_219 p L ec83087_3436_1_72 (ec83087_3436_1_56 p) (ec83087_3436_1_206 p L) (ec83087_3436_1_235 p L)) (ec83087_3436_1_217 p L ec83087_3436_1_71 (ec83087_3436_1_69 p) (ec83087_3436_1_202 p L) (ec83087_3436_1_236 p L))

private theorem ec83087_3436_1_278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_133 ec83087_3436_1_130) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_277 p L (ec83087_3436_1_59 p).2

private theorem ec83087_3436_1_279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) ec83087_3436_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_36) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_36 ec83087_3436_1_13 (ec83087_3436_1_118 L) (ec83087_3436_1_274 p L)

private theorem ec83087_3436_1_280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_36 (ec83087_3436_1_118 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_36 ec83087_3436_1_13 (ec83087_3436_1_118 L) (ec83087_3436_1_274 p L)

private theorem ec83087_3436_1_281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_36) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_36 ec83087_3436_1_13 (ec83087_3436_1_118 L) (ec83087_3436_1_274 p L)

private theorem ec83087_3436_1_282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) ec83087_3436_1_9 ec83087_3436_1_102 → @Eq Real ec83087_3436_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_108 ec83087_3436_1_102) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_221 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_10) ec83087_3436_1_9 ec83087_3436_1_108 ec83087_3436_1_102 (ec83087_3436_1_273 p L)

private theorem ec83087_3436_1_283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.mul (Nat.succ (nat_lit 4194303999999)) ec83087_3436_1_175) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_226 p L ec83087_3436_1_175 Bool.false (nat_lit 4194303999999) (ec83087_3436_1_278 p L)

private theorem ec83087_3436_1_284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_13)) (Nat.mul (nat_lit 10) ec83087_3436_1_98) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_223 p L ec83087_3436_1_13 ec83087_3436_1_98 (nat_lit 10) (ec83087_3436_1_281 p L)

private theorem ec83087_3436_1_285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_29) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_29 ec83087_3436_1_12 (ec83087_3436_1_96 L) (ec83087_3436_1_280 p L)

private theorem ec83087_3436_1_286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) ec83087_3436_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_29) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_29 ec83087_3436_1_12 (ec83087_3436_1_96 L) (ec83087_3436_1_280 p L)

private theorem ec83087_3436_1_287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_29 (ec83087_3436_1_96 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_29 ec83087_3436_1_12 (ec83087_3436_1_96 L) (ec83087_3436_1_280 p L)

private theorem ec83087_3436_1_288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3436_1_54 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec83087_3436_1_11 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_144 ec83087_3436_1_106) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_221 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec83087_3436_1_11 p)) (ec83087_3436_1_54 p) ec83087_3436_1_144 ec83087_3436_1_106 (ec83087_3436_1_223 p L (ec83087_3436_1_11 p) ec83087_3436_1_143 (nat_lit 100) (ec83087_3436_1_219 p L ec83087_3436_1_78 (ec83087_3436_1_11 p) (ec83087_3436_1_213 p L) (ec83087_3436_1_220 p L))) (ec83087_3436_1_265 p L)

private theorem ec83087_3436_1_289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_144 ec83087_3436_1_106) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_288 p L (ec83087_3436_1_43 p).2.1

private theorem ec83087_3436_1_290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE ec83087_3436_1_79 (ec83087_3436_1_31 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_137 ec83087_3436_1_112) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_222 p L ec83087_3436_1_79 (ec83087_3436_1_31 p) ec83087_3436_1_137 ec83087_3436_1_112 (ec83087_3436_1_219 p L ec83087_3436_1_75 ec83087_3436_1_79 (ec83087_3436_1_209 p L) (ec83087_3436_1_233 p L)) (ec83087_3436_1_254 p L)

private theorem ec83087_3436_1_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) ec83087_3436_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_14) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_14 ec83087_3436_1_53 (ec83087_3436_1_48 L) (ec83087_3436_1_287 p L)

private theorem ec83087_3436_1_292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_14 (ec83087_3436_1_48 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_14 ec83087_3436_1_53 (ec83087_3436_1_48 L) (ec83087_3436_1_287 p L)

private theorem ec83087_3436_1_293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_14) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_14 ec83087_3436_1_53 (ec83087_3436_1_48 L) (ec83087_3436_1_287 p L)

private theorem ec83087_3436_1_294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_9) ec83087_3436_1_101 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9)) (Nat.add ec83087_3436_1_100 ec83087_3436_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_3436_1_216 p L) ec83087_3436_1_25 ec83087_3436_1_9 ec83087_3436_1_100 ec83087_3436_1_101 (ec83087_3436_1_284 p L)

private theorem ec83087_3436_1_295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) ec83087_3436_1_79 ec83087_3436_1_138 → @Eq Real ec83087_3436_1_79 ec83087_3436_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_94 ec83087_3436_1_138) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_221 p L ec83087_3436_1_12 ec83087_3436_1_79 ec83087_3436_1_94 ec83087_3436_1_138 (ec83087_3436_1_285 p L)

private theorem ec83087_3436_1_296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) ec83087_3436_1_181 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_177 ec83087_3436_1_181) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_225 p L ec83087_3436_1_177 ec83087_3436_1_181 Bool.false Bool.false (ec83087_3436_1_283 p L)

private theorem ec83087_3436_1_297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (ec83087_3436_1_69 p) (ec83087_3436_1_27 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_131 ec83087_3436_1_126) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_222 p L (ec83087_3436_1_69 p) (ec83087_3436_1_27 p) ec83087_3436_1_131 ec83087_3436_1_126 (ec83087_3436_1_219 p L ec83087_3436_1_71 (ec83087_3436_1_69 p) (ec83087_3436_1_202 p L) (ec83087_3436_1_236 p L)) (ec83087_3436_1_217 p L ec83087_3436_1_68 (ec83087_3436_1_27 p) (ec83087_3436_1_201 p L) (ec83087_3436_1_237 p L))

private theorem ec83087_3436_1_298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_131 ec83087_3436_1_126) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_297 p L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_3436_1_62 p) (ec83087_3436_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1 (ec83087_3436_1_59 p).1)

private theorem ec83087_3436_1_299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.mul (Nat.succ (nat_lit 63)) ec83087_3436_1_172) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_226 p L ec83087_3436_1_172 Bool.false (nat_lit 63) (ec83087_3436_1_289 p L)

private theorem ec83087_3436_1_300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (ec83087_3436_1_3 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_6) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_6 (ec83087_3436_1_3 L) ec83087_3436_1_40 (ec83087_3436_1_292 p L)

private theorem ec83087_3436_1_301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3436_1_3 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_6) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_6 (ec83087_3436_1_3 L) ec83087_3436_1_40 (ec83087_3436_1_292 p L)

private theorem ec83087_3436_1_302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_6 ec83087_3436_1_40 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_6 (ec83087_3436_1_3 L) ec83087_3436_1_40 (ec83087_3436_1_292 p L)

private theorem ec83087_3436_1_303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_3436_1_53) (Nat.mul (nat_lit 100) ec83087_3436_1_90) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_227 p L ec83087_3436_1_53 ec83087_3436_1_90 (nat_lit 100) (ec83087_3436_1_291 p L)

private theorem ec83087_3436_1_304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53)) (Nat.mul (nat_lit 594) ec83087_3436_1_91) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_223 p L ec83087_3436_1_53 ec83087_3436_1_91 (nat_lit 594) (ec83087_3436_1_293 p L)

private theorem ec83087_3436_1_305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) ec83087_3436_1_13 ec83087_3436_1_99 → @Eq Real ec83087_3436_1_13 ec83087_3436_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_91 ec83087_3436_1_99) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_221 p L ec83087_3436_1_53 ec83087_3436_1_13 ec83087_3436_1_91 ec83087_3436_1_99 (ec83087_3436_1_293 p L)

private theorem ec83087_3436_1_306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.mul (Nat.succ (nat_lit 4194303999999)) ec83087_3436_1_170) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_226 p L ec83087_3436_1_170 Bool.false (nat_lit 4194303999999) (ec83087_3436_1_298 p L)

private theorem ec83087_3436_1_307 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) ec83087_3436_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L (nat_lit 1) ec83087_3436_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26426744844060301718156)) (ec83087_3436_1_302 p L)

private theorem ec83087_3436_1_308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L (nat_lit 1) ec83087_3436_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26426744844060301718156)) (ec83087_3436_1_302 p L)

private theorem ec83087_3436_1_309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_137 ec83087_3436_1_112) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_290 p L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec83087_3436_1_77 (ec83087_3436_1_15 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec83087_3436_1_20 ec83087_3436_1_103 (Nat.add ec83087_3436_1_41 ec83087_3436_1_49) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3436_1_77 (nat_lit 0) (ec83087_3436_1_23 ec83087_3436_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_3436_1_114) (ec83087_3436_1_116 ec83087_3436_1_2 ec83087_3436_1_77 ec83087_3436_1_39 ec83087_3436_1_117) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_3436_1_114 ec83087_3436_1_41 ec83087_3436_1_49 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_3436_1_114 ec83087_3436_1_37 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_3436_1_114 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3436_1_24 (nat_lit 0) ec83087_3436_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_3436_1_114) (ec83087_3436_1_115 (nat_lit 1) ec83087_3436_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_3436_1_186) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_3436_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec83087_3436_1_24) ec83087_3436_1_77 ec83087_3436_1_34 ec83087_3436_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_3436_1_114 ec83087_3436_1_24 ec83087_3436_1_28 (nat_lit 10000000000) (ec83087_3436_1_116 (nat_lit 1) ec83087_3436_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_3436_1_186)) (ec83087_3436_1_115 ec83087_3436_1_2 ec83087_3436_1_77 ec83087_3436_1_39 ec83087_3436_1_117) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_3436_1_77 ec83087_3436_1_24 Bool.false (nat_lit 10000000000) (nat_lit 0) ec83087_3436_1_73)))))

private theorem ec83087_3436_1_310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (ec83087_3436_1_65 p) ec83087_3436_1_111 → @LT.lt Real Real.instLT (ec83087_3436_1_3 L) (ec83087_3436_1_65 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_85 ec83087_3436_1_111) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_228 p L (ec83087_3436_1_3 L) (ec83087_3436_1_65 p) ec83087_3436_1_85 ec83087_3436_1_111 (ec83087_3436_1_301 p L)

private theorem ec83087_3436_1_311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) ec83087_3436_1_107 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_97 ec83087_3436_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_222 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) ec83087_3436_1_97 ec83087_3436_1_107 (ec83087_3436_1_304 p L)

private theorem ec83087_3436_1_312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) ec83087_3436_1_164 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_176 ec83087_3436_1_164) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_225 p L ec83087_3436_1_176 ec83087_3436_1_164 Bool.false Bool.false (ec83087_3436_1_299 p L)

private theorem ec83087_3436_1_313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_3436_1_24)) (Nat.mul (nat_lit 69) ec83087_3436_1_84) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_223 p L ec83087_3436_1_24 ec83087_3436_1_84 (nat_lit 69) (ec83087_3436_1_308 p L)

private theorem ec83087_3436_1_314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_3436_1_24) (Nat.mul (nat_lit 1048576) ec83087_3436_1_83) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_227 p L ec83087_3436_1_24 ec83087_3436_1_83 (nat_lit 1048576) (ec83087_3436_1_307 p L)

private theorem ec83087_3436_1_315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.mul (Nat.succ (nat_lit 82463372083199999743)) ec83087_3436_1_169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_226 p L ec83087_3436_1_169 Bool.false (nat_lit 82463372083199999743) (ec83087_3436_1_309 p L)

private theorem ec83087_3436_1_316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) ec83087_3436_1_184 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_173 ec83087_3436_1_184) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_225 p L ec83087_3436_1_173 ec83087_3436_1_184 Bool.false Bool.false (ec83087_3436_1_306 p L)

private theorem ec83087_3436_1_317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3436_1_24 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add (nat_lit 0) ec83087_3436_1_83) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_228 p L OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3436_1_24 (nat_lit 0) ec83087_3436_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_3436_1_216 p L)) (ec83087_3436_1_307 p L)

private theorem ec83087_3436_1_318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add (nat_lit 0) ec83087_3436_1_83) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_317 p L OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec83087_3436_1_319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_3436_1_53) ec83087_3436_1_95 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_3436_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_3436_1_53) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_89 ec83087_3436_1_95) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_228 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_3436_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_3436_1_53) ec83087_3436_1_89 ec83087_3436_1_95 (ec83087_3436_1_313 p L)

private theorem ec83087_3436_1_320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3436_1_66 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_3436_1_27 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_132 ec83087_3436_1_123) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_246 p L (ec83087_3436_1_241 p L)

private theorem ec83087_3436_1_321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_132 ec83087_3436_1_123) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_320 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_3436_1_21 p) ec83087_3436_1_18 ((by decide +kernel))).2.2.1

private theorem ec83087_3436_1_322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.mul (Nat.succ (nat_lit 1884850692810185107734)) ec83087_3436_1_87) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_226 p L ec83087_3436_1_87 Bool.true (nat_lit 1884850692810185107734) (ec83087_3436_1_318 p L)

private theorem ec83087_3436_1_323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.mul (Nat.succ (nat_lit 419430399)) ec83087_3436_1_168) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_226 p L ec83087_3436_1_168 Bool.false (nat_lit 419430399) (ec83087_3436_1_321 p L)

private theorem ec83087_3436_1_324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real ec83087_3436_1_79 ec83087_3436_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_94 ec83087_3436_1_138) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_295 p L (ec83087_3436_1_217 p L ec83087_3436_1_75 ec83087_3436_1_79 (ec83087_3436_1_209 p L) (ec83087_3436_1_233 p L))

private theorem ec83087_3436_1_325 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_94 ec83087_3436_1_138) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_324 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec83087_3436_1_77 Bool.false (nat_lit 10000000000) (nat_lit 1) ec83087_3436_1_73)

private theorem ec83087_3436_1_326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) ec83087_3436_1_166 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_171 ec83087_3436_1_166) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_225 p L ec83087_3436_1_171 ec83087_3436_1_166 Bool.false Bool.false (ec83087_3436_1_323 p L)

private theorem ec83087_3436_1_327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.mul (Nat.succ (nat_lit 82463372083199999743)) ec83087_3436_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_226 p L ec83087_3436_1_163 Bool.false (nat_lit 82463372083199999743) (ec83087_3436_1_325 p L)

private theorem ec83087_3436_1_328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3436_1_58 p) ec83087_3436_1_33) (Nat.add ec83087_3436_1_139 ec83087_3436_1_86) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_224 p L (ec83087_3436_1_58 p) ec83087_3436_1_33 ec83087_3436_1_139 ec83087_3436_1_86 (ec83087_3436_1_217 p L ec83087_3436_1_76 (ec83087_3436_1_58 p) (ec83087_3436_1_211 p L) (ec83087_3436_1_232 p L)) (ec83087_3436_1_314 p L)

private theorem ec83087_3436_1_329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3436_1_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_3436_1_31 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_119 ec83087_3436_1_122) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_263 p L (ec83087_3436_1_251 p L)

private theorem ec83087_3436_1_330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_119 ec83087_3436_1_122) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_329 p L (ec83087_3436_1_30 p ec83087_3436_1_19 ((by decide +kernel))).2.2.1

private theorem ec83087_3436_1_331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.mul (Nat.succ (nat_lit 274877906943999999)) ec83087_3436_1_165) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_226 p L ec83087_3436_1_165 Bool.false (nat_lit 274877906943999999) (ec83087_3436_1_330 p L)

private theorem ec83087_3436_1_332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3436_1_65 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_3436_1_31 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_110 ec83087_3436_1_121) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_267 p L (ec83087_3436_1_258 p L)

private theorem ec83087_3436_1_333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_110 ec83087_3436_1_121) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_332 p L (ec83087_3436_1_30 p ec83087_3436_1_17 ((by decide +kernel))).2.2.1

private theorem ec83087_3436_1_334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) ec83087_3436_1_195 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_167 ec83087_3436_1_195) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_225 p L ec83087_3436_1_167 ec83087_3436_1_195 Bool.false Bool.false (ec83087_3436_1_331 p L)

private theorem ec83087_3436_1_335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.mul (Nat.succ (nat_lit 63)) ec83087_3436_1_162) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_226 p L ec83087_3436_1_162 Bool.false (nat_lit 63) (ec83087_3436_1_333 p L)

private theorem ec83087_3436_1_336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3436_1_56 p) ec83087_3436_1_33) (Nat.add ec83087_3436_1_134 ec83087_3436_1_86) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_224 p L (ec83087_3436_1_56 p) ec83087_3436_1_33 ec83087_3436_1_134 ec83087_3436_1_86 (ec83087_3436_1_217 p L ec83087_3436_1_72 (ec83087_3436_1_56 p) (ec83087_3436_1_206 p L) (ec83087_3436_1_235 p L)) (ec83087_3436_1_314 p L)

private theorem ec83087_3436_1_337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_177 ec83087_3436_1_181) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_296 p L (ec83087_3436_1_248 p L)

private theorem ec83087_3436_1_338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_173 ec83087_3436_1_184) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_316 p L (ec83087_3436_1_239 p L)

private theorem ec83087_3436_1_339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) ec83087_3436_1_208 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_198 ec83087_3436_1_208) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_225 p L ec83087_3436_1_198 ec83087_3436_1_208 Bool.false Bool.true (ec83087_3436_1_338 p L)

private theorem ec83087_3436_1_340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real ec83087_3436_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_108 ec83087_3436_1_102) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_282 p L (ec83087_3436_1_276 p L)

private theorem ec83087_3436_1_341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_108 ec83087_3436_1_102) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_340 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec83087_3436_1_342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LT.lt Real Real.instLT (ec83087_3436_1_3 L) (ec83087_3436_1_65 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_85 ec83087_3436_1_111) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_310 p L (ec83087_3436_1_261 p L)

private theorem ec83087_3436_1_343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.mul (Nat.succ (nat_lit 82463372083199999743)) ec83087_3436_1_157) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_226 p L ec83087_3436_1_157 Bool.false (nat_lit 82463372083199999743) (ec83087_3436_1_341 p L)

private theorem ec83087_3436_1_344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (ec83087_3436_1_54 p) (ec83087_3436_1_3 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_109 ec83087_3436_1_88) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_271 p L (ec83087_3436_1_300 p L)

private theorem ec83087_3436_1_345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_109 ec83087_3436_1_88) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3436_1_344 p L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_3436_1_50 p) L hL (ec83087_3436_1_129 p))

private theorem ec83087_3436_1_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9)) (Nat.add ec83087_3436_1_100 ec83087_3436_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_294 p L (ec83087_3436_1_275 p L)

private theorem ec83087_3436_1_347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) ec83087_3436_1_193 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_158 ec83087_3436_1_193) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_225 p L ec83087_3436_1_158 ec83087_3436_1_193 Bool.false Bool.false (ec83087_3436_1_343 p L)

private theorem ec83087_3436_1_348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.mul (Nat.succ (nat_lit 63)) ec83087_3436_1_150) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3436_1_226 p L ec83087_3436_1_150 Bool.false (nat_lit 63) (ec83087_3436_1_345 p L hL)

private theorem ec83087_3436_1_349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) ec83087_3436_1_12 ec83087_3436_1_93 → @Eq Real ec83087_3436_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_153 ec83087_3436_1_93) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_221 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9) ec83087_3436_1_12 ec83087_3436_1_153 ec83087_3436_1_93 (ec83087_3436_1_346 p L)

private theorem ec83087_3436_1_350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_97 ec83087_3436_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_311 p L (ec83087_3436_1_272 p L)

private theorem ec83087_3436_1_351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_97 ec83087_3436_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_350 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec83087_3436_1_352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real ec83087_3436_1_13 ec83087_3436_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_91 ec83087_3436_1_99) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_305 p L (ec83087_3436_1_279 p L)

private theorem ec83087_3436_1_353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_91 ec83087_3436_1_99) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_352 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec83087_3436_1_354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.mul (Nat.succ (nat_lit 3221225471999999989)) ec83087_3436_1_154) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_226 p L ec83087_3436_1_154 Bool.false (nat_lit 3221225471999999989) (ec83087_3436_1_351 p L)

private theorem ec83087_3436_1_355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.mul (Nat.succ (nat_lit 824633720831999997439)) ec83087_3436_1_148) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_226 p L ec83087_3436_1_148 Bool.false (nat_lit 824633720831999997439) (ec83087_3436_1_353 p L)

private theorem ec83087_3436_1_356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3436_1_66 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3436_1_58 p) ec83087_3436_1_33) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_128 ec83087_3436_1_161) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_252 p L (ec83087_3436_1_328 p L)

private theorem ec83087_3436_1_357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_128 ec83087_3436_1_161) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_356 p L ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_3436_1_58 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_3436_1_21 p) ec83087_3436_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1)

private theorem ec83087_3436_1_358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) ec83087_3436_1_174 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_156 ec83087_3436_1_174) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_225 p L ec83087_3436_1_156 ec83087_3436_1_174 Bool.false Bool.false (ec83087_3436_1_354 p L)

private theorem ec83087_3436_1_359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.mul (Nat.succ (nat_lit 6399)) ec83087_3436_1_189) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_226 p L ec83087_3436_1_189 Bool.true (nat_lit 6399) (ec83087_3436_1_357 p L)

private theorem ec83087_3436_1_360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) ec83087_3436_1_152 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_190 ec83087_3436_1_152) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_225 p L ec83087_3436_1_190 ec83087_3436_1_152 Bool.true Bool.false (ec83087_3436_1_359 p L)

private theorem ec83087_3436_1_361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_3436_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_3436_1_53) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_89 ec83087_3436_1_95) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_319 p L (ec83087_3436_1_303 p L)

private theorem ec83087_3436_1_362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_89 ec83087_3436_1_95) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_361 p L OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec83087_3436_1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.mul (Nat.succ (nat_lit 27380416511999999914)) ec83087_3436_1_145) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_226 p L ec83087_3436_1_145 Bool.true (nat_lit 27380416511999999914) (ec83087_3436_1_362 p L)

private theorem ec83087_3436_1_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3436_1_67 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3436_1_56 p) ec83087_3436_1_33) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_125 ec83087_3436_1_160) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_259 p L (ec83087_3436_1_336 p L)

private theorem ec83087_3436_1_365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_125 ec83087_3436_1_160) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_364 p L ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_3436_1_56 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_3436_1_15 p) ec83087_3436_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)

private theorem ec83087_3436_1_366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) ec83087_3436_1_200 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_147 ec83087_3436_1_200) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_225 p L ec83087_3436_1_147 ec83087_3436_1_200 Bool.true Bool.false (ec83087_3436_1_363 p L)

private theorem ec83087_3436_1_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.mul (Nat.succ (nat_lit 4194303999999)) ec83087_3436_1_187) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_226 p L ec83087_3436_1_187 Bool.true (nat_lit 4194303999999) (ec83087_3436_1_365 p L)

private theorem ec83087_3436_1_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) ec83087_3436_1_199 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_188 ec83087_3436_1_199) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_225 p L ec83087_3436_1_188 ec83087_3436_1_199 Bool.true Bool.true (ec83087_3436_1_367 p L)

private theorem ec83087_3436_1_369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_171 ec83087_3436_1_166) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_326 p L (ec83087_3436_1_327 p L)

private theorem ec83087_3436_1_370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_176 ec83087_3436_1_164) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_312 p L (ec83087_3436_1_335 p L)

private theorem ec83087_3436_1_371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) ec83087_3436_1_205 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_196 ec83087_3436_1_205) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_225 p L ec83087_3436_1_196 ec83087_3436_1_205 Bool.false Bool.false (ec83087_3436_1_370 p L)

private theorem ec83087_3436_1_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real ec83087_3436_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_153 ec83087_3436_1_93) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_349 p L (ec83087_3436_1_286 p L)

private theorem ec83087_3436_1_373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_153 ec83087_3436_1_93) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_372 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec83087_3436_1_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.mul (Nat.succ (nat_lit 82463372083199999743)) ec83087_3436_1_183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_226 p L ec83087_3436_1_183 Bool.false (nat_lit 82463372083199999743) (ec83087_3436_1_373 p L)

private theorem ec83087_3436_1_375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) ec83087_3436_1_149 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_185 ec83087_3436_1_149) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_225 p L ec83087_3436_1_185 ec83087_3436_1_149 Bool.false Bool.false (ec83087_3436_1_374 p L)

private theorem ec83087_3436_1_376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_156 ec83087_3436_1_174) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_358 p L (ec83087_3436_1_315 p L)

private theorem ec83087_3436_1_377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_147 ec83087_3436_1_200) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_366 p L (ec83087_3436_1_337 p L)

private theorem ec83087_3436_1_378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_190 ec83087_3436_1_152) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3436_1_360 p L (ec83087_3436_1_348 p L hL)

private theorem ec83087_3436_1_379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_167 ec83087_3436_1_195) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_334 p L (ec83087_3436_1_369 p L)

private theorem ec83087_3436_1_380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_185 ec83087_3436_1_149) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_375 p L (ec83087_3436_1_355 p L)

private theorem ec83087_3436_1_381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) ec83087_3436_1_203 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_194 ec83087_3436_1_203) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_225 p L ec83087_3436_1_194 ec83087_3436_1_203 Bool.false Bool.false (ec83087_3436_1_380 p L)

private theorem ec83087_3436_1_382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_158 ec83087_3436_1_193) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_347 p L (ec83087_3436_1_376 p L)

private theorem ec83087_3436_1_383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_188 ec83087_3436_1_199) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3436_1_368 p L (ec83087_3436_1_378 p L hL)

private theorem ec83087_3436_1_384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_196 ec83087_3436_1_205) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_371 p L (ec83087_3436_1_379 p L)

private theorem ec83087_3436_1_385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_198 ec83087_3436_1_208) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3436_1_339 p L (ec83087_3436_1_383 p L hL)

private theorem ec83087_3436_1_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_194 ec83087_3436_1_203) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_381 p L (ec83087_3436_1_382 p L)

private theorem ec83087_3436_1_387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) ec83087_3436_1_229 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_212 ec83087_3436_1_229) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_225 p L ec83087_3436_1_212 ec83087_3436_1_229 Bool.false Bool.true (ec83087_3436_1_386 p L)

private theorem ec83087_3436_1_388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_212 ec83087_3436_1_229) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3436_1_387 p L (ec83087_3436_1_385 p L hL)

private theorem ec83087_3436_1_389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_225 p L

private theorem ec83087_3436_1_390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → Not (@LE.le Real Real.instLE (ec83087_3436_1_57 p) L) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (h : Not (@LE.le Real Real.instLE (ec83087_3436_1_57 p) L)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) (Nat.add ec83087_3436_1_230 ec83087_3436_1_231) (ec83087_3436_1_389 p L ec83087_3436_1_230 ec83087_3436_1_231 Bool.true Bool.true (ec83087_3436_1_389 p L ec83087_3436_1_210 ec83087_3436_1_214 Bool.true Bool.false (ec83087_3436_1_389 p L ec83087_3436_1_182 ec83087_3436_1_204 Bool.true Bool.true (ec83087_3436_1_389 p L ec83087_3436_1_155 ec83087_3436_1_92 Bool.true Bool.true (ec83087_3436_1_226 p L ec83087_3436_1_151 Bool.true (nat_lit 63) (ec83087_3436_1_342 p L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false L (ec83087_3436_1_57 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec83087_3436_1_57 p) L h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_3436_1_50 p) L (ec83087_3436_1_129 p) hL)))) (ec83087_3436_1_322 p L)) (ec83087_3436_1_377 p L)) (ec83087_3436_1_384 p L)) (ec83087_3436_1_388 p L hL)) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma scales (hL : p.X ^ 100 ≤ L) : Scales p.s L (L / (8 * p.s)) :=
  Scales.of_ge_q842 (by 
                     exact (@Classical.byContradiction (@LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))) (OAI.NumberTheory.ABC.Effective.Params.s p)) fun (h : Not (@LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))) (OAI.NumberTheory.ABC.Effective.Params.s p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (Nat.add (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (Nat.mul (nat_lit 1000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 10000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))))) (Nat.add (Nat.mul (Nat.succ (nat_lit 9999998999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (Nat.mul (nat_lit 1000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))))
    (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 10000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))))) (Nat.add (Nat.mul (Nat.succ (nat_lit 9999998999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))))) Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (Nat.mul (nat_lit 1000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 10000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (nat_lit 1)))) Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (Nat.mul (nat_lit 1000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008)
    (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)) (nat_lit 1000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real
    (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008)
    (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat
    (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (Nat.mul (nat_lit 10000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))))
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)) (nat_lit 10000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))
    (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast
    (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast
    (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 10000000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))))) (OAI.NumberTheory.ABC.Effective.Params.s_lo p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (Nat.mul (Nat.succ (nat_lit 9999998999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))))) Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1))) Bool.true (nat_lit 9999998999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast
    (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1)
    (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1)
    (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat
    (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000)
    (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe_q842 (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))) (OAI.NumberTheory.ABC.Effective.Params.s p) h).1))) ((by decide +kernel)))) (by 
                                            exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec83087_3436_1_57 p) L) (ec83087_3436_1_390 p L hL)))

variable {P : PacketSys (G p.s ℤ)}
  (hL : p.X ^ 100 ≤ L) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
  (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν)

include hL hm fit

omit fit hm hL in
private theorem ec83087_4450_1_21 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

omit fit hm hL in
private theorem ec83087_4450_1_41 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_21 p).1

omit fit hm hL in
private theorem ec83087_4450_1_52 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hm hL in
private theorem ec83087_4450_1_105 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec83087_4450_1_59 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec83087_4450_1_59) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec83087_4450_1_59) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt_q842 ec83087_4450_1_59

omit fit hm hL in
private theorem ec83087_4450_1_155 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_73 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LE.le Real Real.instLE (ec83087_4450_1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_4450_1_73 p)

omit fit hm hL in
private theorem ec83087_4450_1_158 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel))

omit fit hm hL in
private theorem ec83087_4450_1_161 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

omit fit hm hL in
private theorem ec83087_4450_1_183 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_4450_1_138), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_4450_1_138 s ec83087_4450_1_138 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 12) ec83087_4450_1_138

omit fit hm hL in
private theorem ec83087_4450_1_218 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_4450_1_138) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_4450_1_138 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_4450_1_138 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_138 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 12) ec83087_4450_1_138

omit fit hm hL in
private theorem ec83087_4450_1_220 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_4450_1_138) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_4450_1_138 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_4450_1_138 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_138 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 12) ec83087_4450_1_138

omit fit hm hL in
private theorem ec83087_4450_1_240 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_4450_1_138) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_4450_1_138 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_4450_1_138 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 12) ec83087_4450_1_138

omit fit hm hL in
private theorem ec83087_4450_1_242 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_4450_1_138) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_4450_1_138 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_4450_1_138 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec83087_4450_1_138 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_4450_1_138 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 12) ec83087_4450_1_138

omit fit hm hL in
private theorem ec83087_4450_1_253 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_180 → @LT.lt Real Real.instLT ec83087_4450_1_180 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_180

omit fit hm hL in
private theorem ec83087_4450_1_307 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

omit fit hm hL in
private theorem ec83087_4450_1_312 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

omit fit hm hL in
private theorem ec83087_4450_1_314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_4450_1_57)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_4450_1_57)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_4450_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_4450_1_57) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_52 p ec83087_4450_1_57 ((by decide +kernel))).2

omit fit hm hL in
private theorem ec83087_4450_1_347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_65 p) ec83087_4450_1_58) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_4450_1_65 p) ec83087_4450_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

omit fit hm hL in
private theorem ec83087_4450_1_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) ec83087_4450_1_66)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) ec83087_4450_1_66)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_4450_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_73 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LE.le Real Real.instLE (ec83087_4450_1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) ec83087_4450_1_66) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_155 p ec83087_4450_1_66 ((by decide +kernel))).2

omit fit hm hL in
private theorem ec83087_4450_1_379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) ec83087_4450_1_66)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_4450_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_73 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_372 p).2.1

omit fit hm hL in
private theorem ec83087_4450_1_440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_4450_1_430 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_4450_1_430 p))) (ec83087_4450_1_430 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_4450_1_430 p)

omit fit hm hL in
private theorem ec83087_4450_1_448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_4450_1_430 p))) (ec83087_4450_1_430 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_440 p).2

omit fit hm hL in
private theorem ec83087_4450_1_449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_4450_1_430 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_440 p).1

omit fit hm hL in
private theorem ec83087_4450_1_457 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec83087_4450_1_67 ec83087_4450_1_390 ec83087_4450_1_67 ec83087_4450_1_390 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 44) ec83087_4450_1_67 ec83087_4450_1_390

omit fit hm hL in
private theorem ec83087_4450_1_469 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec83087_4450_1_67 ec83087_4450_1_390 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec83087_4450_1_67 ec83087_4450_1_390) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 44) ec83087_4450_1_67 ec83087_4450_1_390

omit fit hm hL in
private theorem ec83087_4450_1_470 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_4450_1_56 ec83087_4450_1_392 ec83087_4450_1_56 ec83087_4450_1_392 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 12) ec83087_4450_1_56 ec83087_4450_1_392

omit fit hm hL in
private theorem ec83087_4450_1_472 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_4450_1_56 ec83087_4450_1_392 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_4450_1_56 ec83087_4450_1_392) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_56 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 12) ec83087_4450_1_56 ec83087_4450_1_392

omit fit hm hL in
private theorem ec83087_4450_1_473 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_4450_1_56 ec83087_4450_1_392 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_4450_1_56 ec83087_4450_1_392) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_56 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 12) ec83087_4450_1_56 ec83087_4450_1_392

omit fit hm hL in
private theorem ec83087_4450_1_474 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec83087_4450_1_67 ec83087_4450_1_390 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec83087_4450_1_67 ec83087_4450_1_390) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 44) ec83087_4450_1_67 ec83087_4450_1_390

omit fit hm hL in
private theorem ec83087_4450_1_498 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec83087_4450_1_402 ec83087_4450_1_70) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec83087_4450_1_70) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec83087_4450_1_70) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec83087_4450_1_402 ec83087_4450_1_70 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

omit fit hm hL in
private theorem ec83087_4450_1_520 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_180 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec83087_4450_1_180 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear_q842 ec83087_4450_1_180 ec83087_4450_1_106 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 ec83087_4450_1_59))

omit fit hm hL in
private theorem ec83087_4450_1_550 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec83087_4450_1_128 ec83087_4450_1_492 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec83087_4450_1_128 ec83087_4450_1_492) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_128 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 48) ec83087_4450_1_128 ec83087_4450_1_492

omit fit hm hL in
private theorem ec83087_4450_1_551 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec83087_4450_1_128 ec83087_4450_1_492 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec83087_4450_1_128 ec83087_4450_1_492 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 48) ec83087_4450_1_128 ec83087_4450_1_492

omit fit hm hL in
private theorem ec83087_4450_1_552 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec83087_4450_1_128 ec83087_4450_1_492 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec83087_4450_1_128 ec83087_4450_1_492) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_128 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 48) ec83087_4450_1_128 ec83087_4450_1_492

omit fit hm hL in
private theorem ec83087_4450_1_554 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec83087_4450_1_128 ec83087_4450_1_492 ec83087_4450_1_128 ec83087_4450_1_492 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 48) ec83087_4450_1_128 ec83087_4450_1_492

omit fit hm hL in
private theorem ec83087_4450_1_560 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_4450_1_553 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_4450_1_553 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_4450_1_553 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_4450_1_553

omit fit hm hL in
private theorem ec83087_4450_1_562 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_553 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_4450_1_553

omit fit hm hL in
private theorem ec83087_4450_1_576 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec83087_4450_1_69 ec83087_4450_1_531 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec83087_4450_1_69 ec83087_4450_1_531) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 3400) ec83087_4450_1_69 ec83087_4450_1_531

omit fit hm hL in
private theorem ec83087_4450_1_579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec83087_4450_1_72 (ec83087_4450_1_536 p) ec83087_4450_1_72 (ec83087_4450_1_536 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 404) ec83087_4450_1_72 (ec83087_4450_1_536 p)

omit fit hm hL in
private theorem ec83087_4450_1_580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec83087_4450_1_72 (ec83087_4450_1_536 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec83087_4450_1_72 (ec83087_4450_1_536 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_72 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 404) ec83087_4450_1_72 (ec83087_4450_1_536 p)

omit fit hm hL in
private theorem ec83087_4450_1_582 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec83087_4450_1_69 ec83087_4450_1_531 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec83087_4450_1_69 ec83087_4450_1_531) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 3400) ec83087_4450_1_69 ec83087_4450_1_531

omit fit hm hL in
private theorem ec83087_4450_1_583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec83087_4450_1_72 (ec83087_4450_1_536 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec83087_4450_1_72 (ec83087_4450_1_536 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_72 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 404) ec83087_4450_1_72 (ec83087_4450_1_536 p)

omit fit hm hL in
private theorem ec83087_4450_1_585 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec83087_4450_1_69 ec83087_4450_1_531 ec83087_4450_1_69 ec83087_4450_1_531 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 3400) ec83087_4450_1_69 ec83087_4450_1_531

omit fit hm hL in
private theorem ec83087_4450_1_592 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec83087_4450_1_75 ec83087_4450_1_545 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec83087_4450_1_75 ec83087_4450_1_545) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_75 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 676) ec83087_4450_1_75 ec83087_4450_1_545

omit fit hm hL in
private theorem ec83087_4450_1_594 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec83087_4450_1_75 ec83087_4450_1_545 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec83087_4450_1_75 ec83087_4450_1_545) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_75 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 676) ec83087_4450_1_75 ec83087_4450_1_545

omit fit hm hL in
private theorem ec83087_4450_1_597 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec83087_4450_1_75 ec83087_4450_1_545 ec83087_4450_1_75 ec83087_4450_1_545 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 676) ec83087_4450_1_75 ec83087_4450_1_545

omit fit hm hL in
private theorem ec83087_4450_1_609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec83087_4450_1_403 (ec83087_4450_1_433 p)) (ec83087_4450_1_433 p) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_4450_1_403 (ec83087_4450_1_433 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 4))

omit fit hm hL in
private theorem ec83087_4450_1_618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec83087_4450_1_60 (ec83087_4450_1_575 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec83087_4450_1_60 (ec83087_4450_1_575 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_60 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 16) ec83087_4450_1_60 (ec83087_4450_1_575 p)

omit fit hm hL in
private theorem ec83087_4450_1_621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec83087_4450_1_60 (ec83087_4450_1_575 p) ec83087_4450_1_60 (ec83087_4450_1_575 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 16) ec83087_4450_1_60 (ec83087_4450_1_575 p)

omit fit hm hL in
private theorem ec83087_4450_1_622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec83087_4450_1_60 (ec83087_4450_1_575 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec83087_4450_1_60 (ec83087_4450_1_575 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_60 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 16) ec83087_4450_1_60 (ec83087_4450_1_575 p)

omit fit hm hL in
private theorem ec83087_4450_1_638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_615 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_615 p) → @LT.lt Real Real.instLT L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_4450_1_615 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_4450_1_615 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_615 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_615 p) → @LE.le Real Real.instLE L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_4450_1_615 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_4450_1_615 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_615 p) → @LE.le Real Real.instLE (ec83087_4450_1_615 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LE.le Real Real.instLE L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_615 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_615 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_4450_1_615 p) L

omit fit hm hL in
private theorem ec83087_4450_1_651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_443 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_4450_1_449 p) (ec83087_4450_1_41 p)

omit fit hm hL in
private theorem ec83087_4450_1_655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_443 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_4450_1_443 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_4450_1_41 p) (ec83087_4450_1_449 p)

omit fit hm hL in
private theorem ec83087_4450_1_697 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641 ec83087_4450_1_86 ec83087_4450_1_641 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641

omit fit hm hL in
private theorem ec83087_4450_1_701 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_86 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641

omit fit hm hL in
private theorem ec83087_4450_1_704 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_86 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641

omit fit hm hL in
private theorem ec83087_4450_1_727 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_4450_1_56 ec83087_4450_1_392 ec83087_4450_1_14 ec83087_4450_1_249 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 12) ec83087_4450_1_56 ec83087_4450_1_392 ec83087_4450_1_14 ec83087_4450_1_47 ec83087_4450_1_249 ec83087_4450_1_470

omit fit hm hL in
private theorem ec83087_4450_1_728 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec83087_4450_1_67 ec83087_4450_1_390 ec83087_4450_1_36 ec83087_4450_1_204 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 44) ec83087_4450_1_67 ec83087_4450_1_390 ec83087_4450_1_36 ec83087_4450_1_45 ec83087_4450_1_204 ec83087_4450_1_457

omit fit hm hL in
private theorem ec83087_4450_1_732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_4450_1_57) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_314 p).1 (ec83087_4450_1_651 p)

omit fit hm hL in
private theorem ec83087_4450_1_740 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_4450_1_537) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec83087_4450_1_537 Bool.false (nat_lit 10000000000) (nat_lit 1) ec83087_4450_1_498

omit fit hm hL in
private theorem ec83087_4450_1_790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_311 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_253 (ec83087_4450_1_311 p L) ec83087_4450_1_520 (ec83087_4450_1_105 (ec83087_4450_1_229 p L) (@Fintype.card_pos (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.ABC.Effective.Params.s p) L) (ec83087_4450_1_53 p L) (@OAI.NumberTheory.ABC.Transport.Box.instNonempty (OAI.NumberTheory.ABC.Effective.Params.s p) L))).1

omit fit hm hL in
private theorem ec83087_4450_1_796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_4450_1_88 (ec83087_4450_1_780 p) ec83087_4450_1_88 (ec83087_4450_1_780 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 20) ec83087_4450_1_88 (ec83087_4450_1_780 p)

omit fit hm hL in
private theorem ec83087_4450_1_798 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_4450_1_88 (ec83087_4450_1_780 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_4450_1_88 (ec83087_4450_1_780 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_88 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 20) ec83087_4450_1_88 (ec83087_4450_1_780 p)

omit fit hm hL in
private theorem ec83087_4450_1_799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_4450_1_88 (ec83087_4450_1_780 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_4450_1_88 (ec83087_4450_1_780 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_88 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 20) ec83087_4450_1_88 (ec83087_4450_1_780 p)

omit fit hm hL in
private theorem ec83087_4450_1_807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero L :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_410 p) L (ec83087_4450_1_732 p) hL

omit fit hm hL in
private theorem ec83087_4450_1_838 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec83087_4450_1_128 ec83087_4450_1_492 ec83087_4450_1_81 ec83087_4450_1_391 :=
  ec83087_4450_1_551 ec83087_4450_1_81 ec83087_4450_1_45 ec83087_4450_1_391 ec83087_4450_1_554

omit fit hm hL in
private theorem ec83087_4450_1_841 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_4450_1_138 (ec83087_4450_1_816 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_4450_1_138 (ec83087_4450_1_816 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_240 (ec83087_4450_1_816 p)

omit fit hm hL in
private theorem ec83087_4450_1_842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_4450_1_138 (ec83087_4450_1_816 p) ec83087_4450_1_138 (ec83087_4450_1_816 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_183 (ec83087_4450_1_816 p)

omit fit hm hL in
private theorem ec83087_4450_1_843 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_4450_1_138 (ec83087_4450_1_816 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_4450_1_138 (ec83087_4450_1_816 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_138 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_220 (ec83087_4450_1_816 p)

omit fit hm hL in
private theorem ec83087_4450_1_844 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_4450_1_138 (ec83087_4450_1_816 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_4450_1_138 (ec83087_4450_1_816 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_138 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_218 (ec83087_4450_1_816 p)

omit fit hm hL in
private theorem ec83087_4450_1_846 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_845 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_845 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_845 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_4450_1_845 p)

omit fit hm hL in
private theorem ec83087_4450_1_847 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_845 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_4450_1_845 p)

omit fit hm hL in
private theorem ec83087_4450_1_874 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec83087_4450_1_72 (ec83087_4450_1_536 p) ec83087_4450_1_4 (ec83087_4450_1_215 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 404) ec83087_4450_1_72 (ec83087_4450_1_536 p) ec83087_4450_1_4 (ec83087_4450_1_428 p) (ec83087_4450_1_215 p) (ec83087_4450_1_579 p)

omit fit hm hL in
private theorem ec83087_4450_1_879 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec83087_4450_1_69 ec83087_4450_1_531 ec83087_4450_1_2 ec83087_4450_1_217 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 3400) ec83087_4450_1_69 ec83087_4450_1_531 ec83087_4450_1_2 ec83087_4450_1_423 ec83087_4450_1_217 ec83087_4450_1_585

omit fit hm hL in
private theorem ec83087_4450_1_892 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec83087_4450_1_75 ec83087_4450_1_545 ec83087_4450_1_20 ec83087_4450_1_274 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 676) ec83087_4450_1_75 ec83087_4450_1_545 ec83087_4450_1_20 ec83087_4450_1_423 ec83087_4450_1_274 ec83087_4450_1_597

omit fit hm hL in
private theorem ec83087_4450_1_922 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec83087_4450_1_60 (ec83087_4450_1_575 p) ec83087_4450_1_23 (ec83087_4450_1_491 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 16) ec83087_4450_1_60 (ec83087_4450_1_575 p) ec83087_4450_1_23 (ec83087_4450_1_153 p) (ec83087_4450_1_491 p) (ec83087_4450_1_621 p)

omit fit hm hL in
private theorem ec83087_4450_1_924 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_4450_1_138 (ec83087_4450_1_905 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_4450_1_138 (ec83087_4450_1_905 p L) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_240 (ec83087_4450_1_905 p L)

omit fit hm hL in
private theorem ec83087_4450_1_928 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_4450_1_138 (ec83087_4450_1_905 p L) ec83087_4450_1_138 (ec83087_4450_1_905 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_183 (ec83087_4450_1_905 p L)

omit fit hm hL in
private theorem ec83087_4450_1_929 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_4450_1_138 (ec83087_4450_1_905 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_4450_1_138 (ec83087_4450_1_905 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_138 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_218 (ec83087_4450_1_905 p L)

omit fit hm hL in
private theorem ec83087_4450_1_930 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_4450_1_138 (ec83087_4450_1_905 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_4450_1_138 (ec83087_4450_1_905 p L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_138 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_220 (ec83087_4450_1_905 p L)

omit fit hm hL in
private theorem ec83087_4450_1_931 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_926 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_4450_1_926 p L)

omit fit hm hL in
private theorem ec83087_4450_1_932 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_926 p L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_926 p L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_926 p L) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_4450_1_926 p L)

omit fit hm hL in
private theorem ec83087_4450_1_955 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec83087_4450_1_128 ec83087_4450_1_492 ec83087_4450_1_31 ec83087_4450_1_212 :=
  ec83087_4450_1_551 ec83087_4450_1_31 ec83087_4450_1_42 ec83087_4450_1_212 ec83087_4450_1_838

omit fit hm hL in
private theorem ec83087_4450_1_964 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641 ec83087_4450_1_18 ec83087_4450_1_259 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641 ec83087_4450_1_18 ec83087_4450_1_537 ec83087_4450_1_259 ec83087_4450_1_697

omit fit hm hL in
private theorem ec83087_4450_1_1030 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_4450_1_88 (ec83087_4450_1_780 p) ec83087_4450_1_34 (ec83087_4450_1_483 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 20) ec83087_4450_1_88 (ec83087_4450_1_780 p) ec83087_4450_1_34 (ec83087_4450_1_615 p) (ec83087_4450_1_483 p) (ec83087_4450_1_796 p)

omit fit hm hL in
private theorem ec83087_4450_1_1058 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_4450_1_138 (ec83087_4450_1_816 p) ec83087_4450_1_56 (ec83087_4450_1_555 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_841 p ec83087_4450_1_56 (ec83087_4450_1_631 p) (ec83087_4450_1_555 p) (ec83087_4450_1_842 p)

omit fit hm hL in
private theorem ec83087_4450_1_1084 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_4450_1_138 (ec83087_4450_1_905 p L) ec83087_4450_1_56 (ec83087_4450_1_880 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_924 p L ec83087_4450_1_56 (ec83087_4450_1_0 L) (ec83087_4450_1_880 p L) (ec83087_4450_1_928 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1096 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_4450_1_138 (ec83087_4450_1_816 p) ec83087_4450_1_14 (ec83087_4450_1_501 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_841 p ec83087_4450_1_14 ec83087_4450_1_49 (ec83087_4450_1_501 p) (ec83087_4450_1_1058 p)

omit fit hm hL in
private theorem ec83087_4450_1_1121 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_4450_1_138 (ec83087_4450_1_905 p L) ec83087_4450_1_14 (ec83087_4450_1_714 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_924 p L ec83087_4450_1_14 (ec83087_4450_1_631 p) (ec83087_4450_1_714 p L) (ec83087_4450_1_1084 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1138 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_570 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_570 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1142 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_4450_1_1141 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1149 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_4450_1_1141 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1150 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_4450_1_1141 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1163 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_423 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 676) ec83087_4450_1_75 ec83087_4450_1_545 (Nat.add ec83087_4450_1_305 ec83087_4450_1_424) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_423 (nat_lit 0) (ec83087_4450_1_101 ec83087_4450_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_4450_1_598) (ec83087_4450_1_594 ec83087_4450_1_20 ec83087_4450_1_423 ec83087_4450_1_274 ec83087_4450_1_597) (nat_lit 99) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_4450_1_598 ec83087_4450_1_305 ec83087_4450_1_424 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_4450_1_598 ec83087_4450_1_211 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec83087_4450_1_598 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_106 (nat_lit 0) ec83087_4450_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_4450_1_598) (ec83087_4450_1_592 (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec83087_4450_1_892) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_106 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_4450_1_598 ec83087_4450_1_164 ec83087_4450_1_438 ec83087_4450_1_187 ec83087_4450_1_293 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_4450_1_598 ec83087_4450_1_106 ec83087_4450_1_148 (nat_lit 69) (ec83087_4450_1_594 (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec83087_4450_1_892)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_4450_1_598 ec83087_4450_1_423 ec83087_4450_1_188 (nat_lit 100) (ec83087_4450_1_592 ec83087_4450_1_20 ec83087_4450_1_423 ec83087_4450_1_274 ec83087_4450_1_597)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1))

omit fit hm hL in
private theorem ec83087_4450_1_1166 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_47 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_423 ec83087_4450_1_47 ec83087_4450_1_1163 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec83087_4450_1_47 ec83087_4450_1_423 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))

omit fit hm hL in
private theorem ec83087_4450_1_1172 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_537 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641 (Nat.add ec83087_4450_1_310 ec83087_4450_1_411) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_537 (nat_lit 0) (ec83087_4450_1_95 ec83087_4450_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_4450_1_703) (ec83087_4450_1_701 ec83087_4450_1_18 ec83087_4450_1_537 ec83087_4450_1_259 ec83087_4450_1_697) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_4450_1_703 ec83087_4450_1_310 ec83087_4450_1_411 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_4450_1_703 ec83087_4450_1_227 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_4450_1_703 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_106 (nat_lit 0) ec83087_4450_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_4450_1_703) (ec83087_4450_1_704 (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_4450_1_964) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_4450_1_703 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec83087_4450_1_106) ec83087_4450_1_537 ec83087_4450_1_234 ec83087_4450_1_247 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_4450_1_703 ec83087_4450_1_106 ec83087_4450_1_129 (nat_lit 10000000000) (ec83087_4450_1_701 (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_4450_1_964)) (ec83087_4450_1_704 ec83087_4450_1_18 ec83087_4450_1_537 ec83087_4450_1_259 ec83087_4450_1_697) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_4450_1_537 ec83087_4450_1_106 Bool.false (nat_lit 10000000000) (nat_lit 0) ec83087_4450_1_498)))

omit fit hm hL in
private theorem ec83087_4450_1_1174 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_4450_1_537) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_73 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec83087_4450_1_537 (ec83087_4450_1_73 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec83087_4450_1_1172

omit fit hm hL in
private theorem ec83087_4450_1_1175 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_73 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_537 (ec83087_4450_1_73 p) ec83087_4450_1_1172 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

omit fit hm hL in
private theorem ec83087_4450_1_1176 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) ec83087_4450_1_66) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_372 p).1 (ec83087_4450_1_1175 p)

omit fit hm hL in
private theorem ec83087_4450_1_1179 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_615 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_433 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec83087_4450_1_615 p) (ec83087_4450_1_433 p) Bool.false (nat_lit 4) (nat_lit 1) (ec83087_4450_1_609 p) ((by decide +kernel))).1 (ec83087_4450_1_1176 p)

omit fit hm hL in
private theorem ec83087_4450_1_1205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_559 (ec83087_4450_1_1131 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1142 p L ec83087_4450_1_559 (ec83087_4450_1_0 L) (ec83087_4450_1_1131 p L) (ec83087_4450_1_1140 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_615 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ (ec83087_4450_1_638 p L).2.2.2.2.2.2.2.2.2.2.1 ((ec83087_4450_1_638 p L).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 20) ec83087_4450_1_88 (ec83087_4450_1_780 p) (Nat.add ec83087_4450_1_304 ec83087_4450_1_400) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_615 p) (nat_lit 0) (ec83087_4450_1_102 ec83087_4450_1_34) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_4450_1_800 p)) (ec83087_4450_1_799 p ec83087_4450_1_34 (ec83087_4450_1_615 p) (ec83087_4450_1_483 p) (ec83087_4450_1_796 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_4450_1_800 p) ec83087_4450_1_304 ec83087_4450_1_400 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_4450_1_800 p) ec83087_4450_1_232 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_4450_1_800 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_433 p) (nat_lit 0) ec83087_4450_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_4450_1_800 p)) (ec83087_4450_1_798 p (nat_lit 1) (ec83087_4450_1_433 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec83087_4450_1_1030 p)) (ec83087_4450_1_1176 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_4450_1_800 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_4450_1_433 p)) (ec83087_4450_1_615 p) ec83087_4450_1_248 ec83087_4450_1_195 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_4450_1_800 p) (ec83087_4450_1_433 p) ec83087_4450_1_136 (nat_lit 4) (ec83087_4450_1_799 p (nat_lit 1) (ec83087_4450_1_433 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec83087_4450_1_1030 p))) (ec83087_4450_1_798 p ec83087_4450_1_34 (ec83087_4450_1_615 p) (ec83087_4450_1_483 p) (ec83087_4450_1_796 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_4450_1_615 p) (ec83087_4450_1_433 p) Bool.false (nat_lit 4) (nat_lit 0) (ec83087_4450_1_609 p))))) (ec83087_4450_1_807 p L hL))

omit fit hm hL in
private theorem ec83087_4450_1_1209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_542 (ec83087_4450_1_1124 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1142 p L ec83087_4450_1_542 (ec83087_4450_1_631 p) (ec83087_4450_1_1124 p L) (ec83087_4450_1_1205 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_530 (ec83087_4450_1_1116 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1142 p L ec83087_4450_1_530 (ec83087_4450_1_691 p L) (ec83087_4450_1_1116 p L) (ec83087_4450_1_1209 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1214 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_524 (ec83087_4450_1_1113 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1142 p L ec83087_4450_1_524 ec83087_4450_1_47 (ec83087_4450_1_1113 p L) (ec83087_4450_1_1211 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_845 p) (Nat.add (nat_lit 0) ec83087_4450_1_190) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_4450_1_845 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_451 p) (nat_lit 0) ec83087_4450_1_190 (ec83087_4450_1_847 p) (ec83087_4450_1_843 p (nat_lit 1) (ec83087_4450_1_451 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_4450_1_1096 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 16) ec83087_4450_1_60 (ec83087_4450_1_575 p) (Nat.add ec83087_4450_1_350 ec83087_4450_1_398) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_451 p) (nat_lit 0) (ec83087_4450_1_110 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_4450_1_617 p)) (ec83087_4450_1_618 p (nat_lit 1) (ec83087_4450_1_451 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec83087_4450_1_922 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_4450_1_617 p) ec83087_4450_1_350 ec83087_4450_1_398 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_4450_1_617 p) ec83087_4450_1_280 Bool.true (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_4450_1_617 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_153 p) (nat_lit 0) ec83087_4450_1_239 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_4450_1_617 p)) (ec83087_4450_1_622 p ec83087_4450_1_23 (ec83087_4450_1_153 p) (ec83087_4450_1_491 p) (ec83087_4450_1_621 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_556 (ec83087_4450_1_153 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_42 ec83087_4450_1_556 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 48) ec83087_4450_1_128 ec83087_4450_1_492 (Nat.add ec83087_4450_1_355 ec83087_4450_1_646) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_42 (nat_lit 0) (ec83087_4450_1_165 ec83087_4450_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_4450_1_553) (ec83087_4450_1_550 ec83087_4450_1_31 ec83087_4450_1_42 ec83087_4450_1_212 ec83087_4450_1_838) (nat_lit 0) ((by decide +kernel)) (ec83087_4450_1_560 ec83087_4450_1_355 ec83087_4450_1_646 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_4450_1_553 ec83087_4450_1_275 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_4450_1_553 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_47 (nat_lit 0) ec83087_4450_1_222 ec83087_4450_1_562 (ec83087_4450_1_552 (nat_lit 1) ec83087_4450_1_47 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) ec83087_4450_1_955) ec83087_4450_1_1166)) (ec83087_4450_1_560 ec83087_4450_1_369 ec83087_4450_1_548 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec83087_4450_1_553 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_45 (nat_lit 0) ec83087_4450_1_325 ec83087_4450_1_562 (ec83087_4450_1_552 ec83087_4450_1_81 ec83087_4450_1_45 ec83087_4450_1_391 ec83087_4450_1_554) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 44) ec83087_4450_1_67 ec83087_4450_1_390 (Nat.add ec83087_4450_1_308 ec83087_4450_1_413) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_45 (nat_lit 0) (ec83087_4450_1_120 ec83087_4450_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_4450_1_463) (ec83087_4450_1_474 ec83087_4450_1_36 ec83087_4450_1_45 ec83087_4450_1_204 ec83087_4450_1_457) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_4450_1_463 ec83087_4450_1_308 ec83087_4450_1_413 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_4450_1_463 ec83087_4450_1_223 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_4450_1_463 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_48 (nat_lit 0) ec83087_4450_1_156 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_4450_1_463) (ec83087_4450_1_469 (nat_lit 1) ec83087_4450_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec83087_4450_1_728) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 3400) ec83087_4450_1_69 ec83087_4450_1_531 (Nat.add ec83087_4450_1_354 ec83087_4450_1_426) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_48 (nat_lit 0) (ec83087_4450_1_119 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_4450_1_578) (ec83087_4450_1_576 (nat_lit 1) ec83087_4450_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec83087_4450_1_879) (nat_lit 255) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_4450_1_578 ec83087_4450_1_354 ec83087_4450_1_426 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_4450_1_578 ec83087_4450_1_290 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_4450_1_578 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_423 (nat_lit 0) ec83087_4450_1_231 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_4450_1_578) (ec83087_4450_1_582 ec83087_4450_1_2 ec83087_4450_1_423 ec83087_4450_1_217 ec83087_4450_1_585) ec83087_4450_1_1163)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec83087_4450_1_578 ec83087_4450_1_437 ec83087_4450_1_96 ec83087_4450_1_261 ec83087_4450_1_186 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_4450_1_578 ec83087_4450_1_423 ec83087_4450_1_200 (nat_lit 594) (ec83087_4450_1_576 ec83087_4450_1_2 ec83087_4450_1_423 ec83087_4450_1_217 ec83087_4450_1_585)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_4450_1_578 ec83087_4450_1_48 ec83087_4450_1_127 (nat_lit 256) (ec83087_4450_1_582 (nat_lit 1) ec83087_4450_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec83087_4450_1_879)) ec83087_4450_1_312))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_4450_1_463 ec83087_4450_1_122 ec83087_4450_1_45 ec83087_4450_1_250 ec83087_4450_1_191 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_4450_1_463 ec83087_4450_1_48 ec83087_4450_1_143 (nat_lit 10) (ec83087_4450_1_474 (nat_lit 1) ec83087_4450_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec83087_4450_1_728)) (ec83087_4450_1_469 ec83087_4450_1_36 ec83087_4450_1_45 ec83087_4450_1_204 ec83087_4450_1_457) ec83087_4450_1_161))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_4450_1_553 ec83087_4450_1_276 ec83087_4450_1_42 ec83087_4450_1_464 ec83087_4450_1_265 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec83087_4450_1_553 ec83087_4450_1_100 ec83087_4450_1_45 ec83087_4450_1_266 ec83087_4450_1_323 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_4450_1_553 ec83087_4450_1_47 ec83087_4450_1_209 (nat_lit 10) (ec83087_4450_1_550 (nat_lit 1) ec83087_4450_1_47 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) ec83087_4450_1_955)) (ec83087_4450_1_550 ec83087_4450_1_81 ec83087_4450_1_45 ec83087_4450_1_391 ec83087_4450_1_554)) (ec83087_4450_1_552 ec83087_4450_1_31 ec83087_4450_1_42 ec83087_4450_1_212 ec83087_4450_1_838) ec83087_4450_1_307)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec83087_4450_1_556 ec83087_4450_1_42 ec83087_4450_1_740)) (ec83087_4450_1_1174 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_4450_1_617 p) (ec83087_4450_1_230 p) (ec83087_4450_1_451 p) ec83087_4450_1_298 ec83087_4450_1_140 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_4450_1_617 p) (ec83087_4450_1_153 p) ec83087_4450_1_246 (nat_lit 3) (ec83087_4450_1_618 p ec83087_4450_1_23 (ec83087_4450_1_153 p) (ec83087_4450_1_491 p) (ec83087_4450_1_621 p))) (ec83087_4450_1_622 p (nat_lit 1) (ec83087_4450_1_451 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec83087_4450_1_922 p)) (ec83087_4450_1_379 p))))

omit fit hm hL in
private theorem ec83087_4450_1_1221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_845 p) ec83087_4450_1_625 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_845 p) (Nat.add ec83087_4450_1_294 ec83087_4450_1_625) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_846 p ec83087_4450_1_294 ec83087_4450_1_625 Bool.true Bool.false (ec83087_4450_1_1220 p)

omit fit hm hL in
private theorem ec83087_4450_1_1263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (ec83087_4450_1_376 p L) (ec83087_4450_1_691 p L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_746 ec83087_4450_1_766) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1149 p L (ec83087_4450_1_376 p L) (ec83087_4450_1_691 p L) ec83087_4450_1_746 ec83087_4450_1_766 (ec83087_4450_1_1139 p L ec83087_4450_1_513 (ec83087_4450_1_376 p L) (ec83087_4450_1_1105 p) (ec83087_4450_1_1214 p L)) (ec83087_4450_1_1138 p L ec83087_4450_1_530 (ec83087_4450_1_691 p L) (ec83087_4450_1_1116 p L) (ec83087_4450_1_1209 p L))

omit fit hm hL in
private theorem ec83087_4450_1_1271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_845 p) (Nat.add ec83087_4450_1_294 ec83087_4450_1_625) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_1221 p (ec83087_4450_1_846 p ec83087_4450_1_346 ec83087_4450_1_535 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_4450_1_845 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_49 (nat_lit 0) ec83087_4450_1_299 (ec83087_4450_1_847 p) (ec83087_4450_1_843 p ec83087_4450_1_14 ec83087_4450_1_49 (ec83087_4450_1_501 p) (ec83087_4450_1_1058 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 12) ec83087_4450_1_56 ec83087_4450_1_392 (Nat.add ec83087_4450_1_349 ec83087_4450_1_401) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_49 (nat_lit 0) (ec83087_4450_1_97 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_4450_1_462) (ec83087_4450_1_473 (nat_lit 1) ec83087_4450_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec83087_4450_1_727) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_4450_1_462 ec83087_4450_1_349 ec83087_4450_1_401 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_4450_1_462 ec83087_4450_1_282 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_4450_1_462 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_47 (nat_lit 0) ec83087_4450_1_226 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_4450_1_462) (ec83087_4450_1_472 ec83087_4450_1_14 ec83087_4450_1_47 ec83087_4450_1_249 ec83087_4450_1_470) ec83087_4450_1_1166)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_4450_1_462 ec83087_4450_1_121 ec83087_4450_1_49 ec83087_4450_1_269 ec83087_4450_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_4450_1_462 ec83087_4450_1_47 ec83087_4450_1_238 (nat_lit 2) (ec83087_4450_1_473 ec83087_4450_1_14 ec83087_4450_1_47 ec83087_4450_1_249 ec83087_4450_1_470)) (ec83087_4450_1_472 (nat_lit 1) ec83087_4450_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec83087_4450_1_727) ec83087_4450_1_158))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_4450_1_845 p) (ec83087_4450_1_495 p) (ec83087_4450_1_631 p) ec83087_4450_1_420 ec83087_4450_1_334 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_4450_1_845 p) (ec83087_4450_1_451 p) ec83087_4450_1_49 ec83087_4450_1_243 ec83087_4450_1_262 (ec83087_4450_1_844 p (nat_lit 1) (ec83087_4450_1_451 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_4450_1_1096 p)) (ec83087_4450_1_844 p ec83087_4450_1_14 ec83087_4450_1_49 (ec83087_4450_1_501 p) (ec83087_4450_1_1058 p))) (ec83087_4450_1_843 p ec83087_4450_1_56 (ec83087_4450_1_631 p) (ec83087_4450_1_555 p) (ec83087_4450_1_842 p)) (ec83087_4450_1_1179 p)))

omit fit hm hL in
private theorem ec83087_4450_1_1273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_631 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_242 (ec83087_4450_1_816 p) (Nat.add ec83087_4450_1_294 ec83087_4450_1_625) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_631 p) (nat_lit 0) ec83087_4450_1_345 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_4450_1_845 p)) (ec83087_4450_1_844 p ec83087_4450_1_56 (ec83087_4450_1_631 p) (ec83087_4450_1_555 p) (ec83087_4450_1_842 p)) (nat_lit 0) ((by decide +kernel)) (ec83087_4450_1_1271 p)

omit fit hm hL in
private theorem ec83087_4450_1_1279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_926 p L) (Nat.add (nat_lit 0) ec83087_4450_1_299) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_4450_1_926 p L) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_631 p) (nat_lit 0) ec83087_4450_1_299 (ec83087_4450_1_931 p L) (ec83087_4450_1_930 p L ec83087_4450_1_14 (ec83087_4450_1_631 p) (ec83087_4450_1_714 p L) (ec83087_4450_1_1084 p L)) (ec83087_4450_1_1273 p)

omit fit hm hL in
private theorem ec83087_4450_1_1280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_926 p L) ec83087_4450_1_632 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_926 p L) (Nat.add ec83087_4450_1_346 ec83087_4450_1_632) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_932 p L ec83087_4450_1_346 ec83087_4450_1_632 Bool.true Bool.false (ec83087_4450_1_1279 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_926 p L) (Nat.add ec83087_4450_1_346 ec83087_4450_1_632) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_4450_1_1280 p L (ec83087_4450_1_932 p L ec83087_4450_1_366 ec83087_4450_1_533 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_4450_1_926 p L) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_0 L) (nat_lit 0) ec83087_4450_1_334 (ec83087_4450_1_931 p L) (ec83087_4450_1_930 p L ec83087_4450_1_56 (ec83087_4450_1_0 L) (ec83087_4450_1_880 p L) (ec83087_4450_1_928 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_428 p) (ec83087_4450_1_0 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 404) ec83087_4450_1_72 (ec83087_4450_1_536 p) (Nat.add ec83087_4450_1_309 ec83087_4450_1_395) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_428 p) (nat_lit 0) (ec83087_4450_1_113 ec83087_4450_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_4450_1_577 p)) (ec83087_4450_1_583 p ec83087_4450_1_4 (ec83087_4450_1_428 p) (ec83087_4450_1_215 p) (ec83087_4450_1_579 p)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_4450_1_577 p) ec83087_4450_1_309 ec83087_4450_1_395 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_4450_1_577 p) ec83087_4450_1_235 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_4450_1_577 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_43 p) (nat_lit 0) ec83087_4450_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_4450_1_577 p)) (ec83087_4450_1_580 p (nat_lit 1) (ec83087_4450_1_43 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec83087_4450_1_874 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_459 p) (ec83087_4450_1_43 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_430 p) (ec83087_4450_1_459 p) (ec83087_4450_1_347 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_4450_1_459 p) (ec83087_4450_1_430 p) (ec83087_4450_1_448 p))) (ec83087_4450_1_655 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_4450_1_577 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec83087_4450_1_43 p)) (ec83087_4450_1_428 p) ec83087_4450_1_216 ec83087_4450_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_4450_1_577 p) (ec83087_4450_1_43 p) ec83087_4450_1_133 (nat_lit 100) (ec83087_4450_1_583 p (nat_lit 1) (ec83087_4450_1_43 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec83087_4450_1_874 p))) (ec83087_4450_1_580 p ec83087_4450_1_4 (ec83087_4450_1_428 p) (ec83087_4450_1_215 p) (ec83087_4450_1_579 p)) (ec83087_4450_1_314 p).2.1))) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_4450_1_410 p) L hL (ec83087_4450_1_732 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_4450_1_926 p L) (ec83087_4450_1_653 p L) (ec83087_4450_1_691 p L) ec83087_4450_1_468 ec83087_4450_1_190 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_4450_1_926 p L) (ec83087_4450_1_631 p) (ec83087_4450_1_0 L) ec83087_4450_1_262 ec83087_4450_1_345 (ec83087_4450_1_929 p L ec83087_4450_1_14 (ec83087_4450_1_631 p) (ec83087_4450_1_714 p L) (ec83087_4450_1_1084 p L)) (ec83087_4450_1_929 p L ec83087_4450_1_56 (ec83087_4450_1_0 L) (ec83087_4450_1_880 p L) (ec83087_4450_1_928 p L))) (ec83087_4450_1_930 p L (nat_lit 1) (ec83087_4450_1_691 p L) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_4450_1_1121 p L)) (ec83087_4450_1_1208 p L hL)))

omit fit hm hL in
private theorem ec83087_4450_1_1357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_691 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_4450_1_242 (ec83087_4450_1_905 p L) (ec83087_4450_1_352 ec83087_4450_1_632) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_691 p L) (nat_lit 0) ec83087_4450_1_243 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_4450_1_926 p L)) (ec83087_4450_1_929 p L (nat_lit 1) (ec83087_4450_1_691 p L) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_4450_1_1121 p L)) (nat_lit 0) ((by decide +kernel)) (ec83087_4450_1_1352 p L hL)

omit fit hm hL in
private theorem ec83087_4450_1_1358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_691 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_691 p L) (ec83087_4450_1_1357 p L hL)

omit fit hm hL in
private theorem ec83087_4450_1_1359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_351 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_672 p L)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le_q842 Bool.false (ec83087_4450_1_351 p L) (ec83087_4450_1_672 p L) (@OAI.NumberTheory.ABC.Transport.Box.card_bound_q842 (OAI.NumberTheory.ABC.Effective.Params.s p) L (ec83087_4450_1_199 L (ec83087_4450_1_147 (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))))) (ec83087_4450_1_73 p))) (@OAI.NumberTheory.ABC.Effective.Fold.scales p L hL)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_169 (ec83087_4450_1_351 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec83087_4450_1_169 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec83087_4450_1_106 (ec83087_4450_1_311 p L) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (ec83087_4450_1_229 p L)).2 (ec83087_4450_1_790 p L)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec83087_4450_1_1358 p L hL)

omit fit hm hL in
private theorem ec83087_4450_1_1426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_746 ec83087_4450_1_766) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_4450_1_1263 p L (ec83087_4450_1_1359 p L hL)

omit fit hm hL in
private theorem ec83087_4450_1_1430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.mul (Nat.succ (nat_lit 6553599)) ec83087_4450_1_949) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_4450_1_1144 p L ec83087_4450_1_949 Bool.false (nat_lit 6553599) (ec83087_4450_1_1426 p L hL)

omit fit hm hL in
private theorem ec83087_4450_1_1432_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) ec83087_4450_1_971 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_954 ec83087_4450_1_971) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_4450_1_1150 p L ec83087_4450_1_954 ec83087_4450_1_971 Bool.false Bool.false (ec83087_4450_1_1430 p L hL)

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_1432_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_1432_q842_oai
