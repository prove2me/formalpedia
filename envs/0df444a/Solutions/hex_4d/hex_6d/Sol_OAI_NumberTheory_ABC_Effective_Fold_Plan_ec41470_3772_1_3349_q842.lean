-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3772_1_3349_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:36:31.672942+00:00
-- url     : https://prove2.me/submissions/dcc1b24d-ccc0-4ccf-98d8-b1ed59d47cff

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_8e.hex_08.Def_OAIQ842AE013
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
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
import Theorems.hex_38.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_negM_q842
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
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_29.hex_83.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kinv_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_32.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_inv_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_85.hex_e0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_d7.hex_94.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_right_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_de.hex_35.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
import Theorems.hex_e5.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_neg_rule_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_NetworkConstruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

namespace Plan

noncomputable section

variable {p : Params} (r : Plan p) {P : PacketSys (G p.s ℤ)} (b : Pad p P r.pad)

private theorem ec41470_2000_1_10 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec41470_2000_1_11 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_2000_1_10 p).1

private theorem ec41470_2000_1_15 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_2000_1_10 p).2.1

private theorem ec41470_2000_1_64 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_2000_1_26)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_2000_1_26)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_2000_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_2000_1_26) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_2000_1_26 ((by decide +kernel))).2

private theorem ec41470_2000_1_83 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_2000_1_78 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_2000_1_78 p))) (ec41470_2000_1_78 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_2000_1_78 p)

private theorem ec41470_2000_1_86 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_2000_1_78 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_2000_1_83 p).1

private theorem ec41470_2000_1_94 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_2000_1_74 (OAI.NumberTheory.ABC.Effective.Params.H p)) (OAI.NumberTheory.ABC.Effective.Params.H p) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_2000_1_74 (OAI.NumberTheory.ABC.Effective.Params.H p) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_2000_1_199 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.H p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_2000_1_70 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec41470_2000_1_64 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_2000_1_81 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_2000_1_86 p) (ec41470_2000_1_11 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec41470_2000_1_70 p) (ec41470_2000_1_15 p))

private theorem ec41470_2000_1_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)

private theorem ec41470_2000_1_293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2000_1_121 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)

private theorem ec41470_2000_1_294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_121 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)

private theorem ec41470_2000_1_295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_121 (ec41470_2000_1_290 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)

private theorem ec41470_2000_1_296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_2000_1_292 p r)

private theorem ec41470_2000_1_298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_2000_1_292 p r)

private theorem ec41470_2000_1_301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_2000_1_292 p r)

private theorem ec41470_2000_1_302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_2000_1_292 p r)

private theorem ec41470_2000_1_304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_2000_1_292 p r)

private theorem ec41470_2000_1_306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_19) ec41470_2000_1_154 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_2000_1_19)) (Nat.mul n ec41470_2000_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_304 p r ec41470_2000_1_19 ec41470_2000_1_154

private theorem ec41470_2000_1_311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_120 (ec41470_2000_1_289 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_120 (ec41470_2000_1_31 p r) (ec41470_2000_1_289 p) (ec41470_2000_1_295 p r)

private theorem ec41470_2000_1_312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_115 (ec41470_2000_1_287 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_115 (ec41470_2000_1_47 p) (ec41470_2000_1_287 p) (ec41470_2000_1_311 p r)

private theorem ec41470_2000_1_314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_112 (ec41470_2000_1_285 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_112 (ec41470_2000_1_89 p) (ec41470_2000_1_285 p) (ec41470_2000_1_312 p r)

private theorem ec41470_2000_1_315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_111 (ec41470_2000_1_283 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_111 (ec41470_2000_1_88 p) (ec41470_2000_1_283 p) (ec41470_2000_1_314 p r)

private theorem ec41470_2000_1_318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_108 (ec41470_2000_1_282 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_108 (ec41470_2000_1_90 p) (ec41470_2000_1_282 p) (ec41470_2000_1_315 p r)

private theorem ec41470_2000_1_322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_105 (ec41470_2000_1_281 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_105 (ec41470_2000_1_56 p) (ec41470_2000_1_281 p) (ec41470_2000_1_318 p r)

private theorem ec41470_2000_1_326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) (ec41470_2000_1_99 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2000_1_121 ec41470_2000_1_103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_293 p r ec41470_2000_1_103 (ec41470_2000_1_99 p) (ec41470_2000_1_279 p) (ec41470_2000_1_322 p r)

private theorem ec41470_2000_1_327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_103 (ec41470_2000_1_279 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_103 (ec41470_2000_1_99 p) (ec41470_2000_1_279 p) (ec41470_2000_1_322 p r)

private theorem ec41470_2000_1_334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_101 (ec41470_2000_1_275 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_101 (ec41470_2000_1_114 p) (ec41470_2000_1_275 p) (ec41470_2000_1_327 p r)

private theorem ec41470_2000_1_338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_100 (ec41470_2000_1_273 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_100 (ec41470_2000_1_41 p) (ec41470_2000_1_273 p) (ec41470_2000_1_334 p r)

private theorem ec41470_2000_1_344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_97 (ec41470_2000_1_269 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_97 ec41470_2000_1_106 (ec41470_2000_1_269 p) (ec41470_2000_1_338 p r)

private theorem ec41470_2000_1_351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_2000_1_18 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_121 ec41470_2000_1_95) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_294 p r ec41470_2000_1_95 (ec41470_2000_1_18 p) (ec41470_2000_1_266 p) (ec41470_2000_1_344 p r)

private theorem ec41470_2000_1_352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_95 (ec41470_2000_1_266 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_95 (ec41470_2000_1_18 p) (ec41470_2000_1_266 p) (ec41470_2000_1_344 p r)

private theorem ec41470_2000_1_355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_17) ec41470_2000_1_133 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_2000_1_18 p) ec41470_2000_1_17)) (Nat.add ec41470_2000_1_167 ec41470_2000_1_133) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_296 p r (ec41470_2000_1_18 p) ec41470_2000_1_17 ec41470_2000_1_167 ec41470_2000_1_133 (ec41470_2000_1_351 p r)

private theorem ec41470_2000_1_356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_91 (ec41470_2000_1_263 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_91 (ec41470_2000_1_14 p) (ec41470_2000_1_263 p) (ec41470_2000_1_352 p r)

private theorem ec41470_2000_1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_82 (ec41470_2000_1_261 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_82 ec41470_2000_1_13 (ec41470_2000_1_261 p) (ec41470_2000_1_356 p r)

private theorem ec41470_2000_1_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_121 ec41470_2000_1_82) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_294 p r ec41470_2000_1_82 ec41470_2000_1_13 (ec41470_2000_1_261 p) (ec41470_2000_1_356 p r)

private theorem ec41470_2000_1_365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) ec41470_2000_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2000_1_121 ec41470_2000_1_82) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_293 p r ec41470_2000_1_82 ec41470_2000_1_13 (ec41470_2000_1_261 p) (ec41470_2000_1_356 p r)

private theorem ec41470_2000_1_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_2000_1_13)) (Nat.mul (nat_lit 10) ec41470_2000_1_161) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_304 p r ec41470_2000_1_13 ec41470_2000_1_161 (nat_lit 10) (ec41470_2000_1_364 p r)

private theorem ec41470_2000_1_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) (Nat.mul (nat_lit 256) ec41470_2000_1_160) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_298 p r ec41470_2000_1_13 ec41470_2000_1_160 (nat_lit 256) (ec41470_2000_1_365 p r)

private theorem ec41470_2000_1_371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_76 (ec41470_2000_1_258 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_76 (ec41470_2000_1_75 p) (ec41470_2000_1_258 p) (ec41470_2000_1_363 p r)

private theorem ec41470_2000_1_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) ec41470_2000_1_16 ec41470_2000_1_153 → @Eq Real ec41470_2000_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_2000_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_165 ec41470_2000_1_153) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_302 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_2000_1_13) ec41470_2000_1_16 ec41470_2000_1_165 ec41470_2000_1_153 (ec41470_2000_1_367 p r)

private theorem ec41470_2000_1_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_73 (ec41470_2000_1_255 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_73 ec41470_2000_1_19 (ec41470_2000_1_255 p) (ec41470_2000_1_371 p r)

private theorem ec41470_2000_1_375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_121 ec41470_2000_1_73) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_294 p r ec41470_2000_1_73 ec41470_2000_1_19 (ec41470_2000_1_255 p) (ec41470_2000_1_371 p r)

private theorem ec41470_2000_1_377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_2000_1_19)) (Nat.mul (nat_lit 10) ec41470_2000_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_306 p r (nat_lit 10) (ec41470_2000_1_375 p r)

private theorem ec41470_2000_1_378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec41470_2000_1_19)) (Nat.mul (nat_lit 1) ec41470_2000_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_306 p r (nat_lit 1) (ec41470_2000_1_375 p r)

private theorem ec41470_2000_1_379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_69 (ec41470_2000_1_250 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_69 ec41470_2000_1_16 (ec41470_2000_1_250 p) (ec41470_2000_1_374 p r)

private theorem ec41470_2000_1_380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) ec41470_2000_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2000_1_121 ec41470_2000_1_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_293 p r ec41470_2000_1_69 ec41470_2000_1_16 (ec41470_2000_1_250 p) (ec41470_2000_1_374 p r)

private theorem ec41470_2000_1_381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_121 ec41470_2000_1_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_294 p r ec41470_2000_1_69 ec41470_2000_1_16 (ec41470_2000_1_250 p) (ec41470_2000_1_374 p r)

private theorem ec41470_2000_1_383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_16) ec41470_2000_1_152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16)) (Nat.add ec41470_2000_1_156 ec41470_2000_1_152) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_296 p r ec41470_2000_1_33 ec41470_2000_1_16 ec41470_2000_1_156 ec41470_2000_1_152 (ec41470_2000_1_377 p r)

private theorem ec41470_2000_1_384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_13) ec41470_2000_1_161 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_35 ec41470_2000_1_13)) (Nat.add ec41470_2000_1_157 ec41470_2000_1_161) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_296 p r ec41470_2000_1_35 ec41470_2000_1_13 ec41470_2000_1_157 ec41470_2000_1_161 (ec41470_2000_1_378 p r)

private theorem ec41470_2000_1_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_67 (ec41470_2000_1_229 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_67 (ec41470_2000_1_78 p) (ec41470_2000_1_229 p) (ec41470_2000_1_379 p r)

private theorem ec41470_2000_1_394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_65 (ec41470_2000_1_208 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_65 (ec41470_2000_1_93 p) (ec41470_2000_1_208 p) (ec41470_2000_1_386 p r)

private theorem ec41470_2000_1_400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) ec41470_2000_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2000_1_121 ec41470_2000_1_59) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_293 p r ec41470_2000_1_59 ec41470_2000_1_12 (ec41470_2000_1_198 p) (ec41470_2000_1_394 p r)

private theorem ec41470_2000_1_401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_59 (ec41470_2000_1_198 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_59 ec41470_2000_1_12 (ec41470_2000_1_198 p) (ec41470_2000_1_394 p r)

private theorem ec41470_2000_1_406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_52 (ec41470_2000_1_173 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_52 (ec41470_2000_1_80 p) (ec41470_2000_1_173 p) (ec41470_2000_1_401 p r)

private theorem ec41470_2000_1_409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_121 ec41470_2000_1_42) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_294 p r ec41470_2000_1_42 ec41470_2000_1_77 (ec41470_2000_1_127 p) (ec41470_2000_1_406 p r)

private theorem ec41470_2000_1_410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_42 (ec41470_2000_1_127 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_42 ec41470_2000_1_77 (ec41470_2000_1_127 p) (ec41470_2000_1_406 p r)

private theorem ec41470_2000_1_414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_121 ec41470_2000_1_29) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_294 p r ec41470_2000_1_29 ec41470_2000_1_17 (ec41470_2000_1_110 p) (ec41470_2000_1_410 p r)

private theorem ec41470_2000_1_415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) ec41470_2000_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2000_1_121 ec41470_2000_1_29) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_293 p r ec41470_2000_1_29 ec41470_2000_1_17 (ec41470_2000_1_110 p) (ec41470_2000_1_410 p r)

private theorem ec41470_2000_1_417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_2000_1_77)) (Nat.mul (nat_lit 594) ec41470_2000_1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_304 p r ec41470_2000_1_77 ec41470_2000_1_136 (nat_lit 594) (ec41470_2000_1_409 p r)

private theorem ec41470_2000_1_423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) ec41470_2000_1_163 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_2000_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_140 ec41470_2000_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_301 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_2000_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) ec41470_2000_1_140 ec41470_2000_1_163 (ec41470_2000_1_417 p r)

private theorem ec41470_2000_1_453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_35 ec41470_2000_1_13)) (Nat.add ec41470_2000_1_157 ec41470_2000_1_161) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_384 p r (ec41470_2000_1_364 p r)

private theorem ec41470_2000_1_456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) ec41470_2000_1_17 ec41470_2000_1_134 → @Eq Real ec41470_2000_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_35 ec41470_2000_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_218 ec41470_2000_1_134) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_302 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_35 ec41470_2000_1_13) ec41470_2000_1_17 ec41470_2000_1_218 ec41470_2000_1_134 (ec41470_2000_1_453 p r)

private theorem ec41470_2000_1_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_2000_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_2000_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_165 ec41470_2000_1_153) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_372 p r (ec41470_2000_1_380 p r)

private theorem ec41470_2000_1_459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_165 ec41470_2000_1_153) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_458 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec41470_2000_1_465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16)) (Nat.add ec41470_2000_1_156 ec41470_2000_1_152) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_383 p r (ec41470_2000_1_381 p r)

private theorem ec41470_2000_1_466 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_2000_1_18 p) ec41470_2000_1_17)) (Nat.add ec41470_2000_1_167 ec41470_2000_1_133) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_355 p r (ec41470_2000_1_414 p r)

private theorem ec41470_2000_1_467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) ec41470_2000_1_12 ec41470_2000_1_147 → @Eq Real ec41470_2000_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_212 ec41470_2000_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_302 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16) ec41470_2000_1_12 ec41470_2000_1_212 ec41470_2000_1_147 (ec41470_2000_1_465 p r)

private theorem ec41470_2000_1_468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (ec41470_2000_1_99 p) ec41470_2000_1_178 → @Eq Real (ec41470_2000_1_99 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_2000_1_18 p) ec41470_2000_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_209 ec41470_2000_1_178) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_302 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_2000_1_18 p) ec41470_2000_1_17) (ec41470_2000_1_99 p) ec41470_2000_1_209 ec41470_2000_1_178 (ec41470_2000_1_466 p r)

private theorem ec41470_2000_1_471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_2000_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_140 ec41470_2000_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_423 p r (ec41470_2000_1_368 p r)

private theorem ec41470_2000_1_472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_140 ec41470_2000_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_471 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec41470_2000_1_487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_2000_1_99 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_2000_1_18 p) ec41470_2000_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_209 ec41470_2000_1_178) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_468 p r (ec41470_2000_1_326 p r)

private theorem ec41470_2000_1_488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_209 ec41470_2000_1_178) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_487 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_2000_1_96 p) (OAI.NumberTheory.ABC.Effective.Params.H p) Bool.false (nat_lit 10) (nat_lit 1) (ec41470_2000_1_94 p) ((by decide +kernel))).1 (ec41470_2000_1_199 p))

private theorem ec41470_2000_1_501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_2000_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_35 ec41470_2000_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_218 ec41470_2000_1_134) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_456 p r (ec41470_2000_1_415 p r)

private theorem ec41470_2000_1_502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_218 ec41470_2000_1_134) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_501 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec41470_2000_1_503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_2000_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_212 ec41470_2000_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_467 p r (ec41470_2000_1_400 p r)

private theorem ec41470_2000_1_504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_212 ec41470_2000_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_503 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec41470_3772_1_1 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

private theorem ec41470_3772_1_10 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec41470_3772_1_19 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 7)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 7) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv_q842 Bool.false (nat_lit 7)

private theorem ec41470_3772_1_59 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_10 p).1

private theorem ec41470_3772_1_60 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_10 p).2

private theorem ec41470_3772_1_61 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))))) (And (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (@OAI.NumberTheory.ABC.Effective.Fold.Plan.bounds p r).2

private theorem ec41470_3772_1_64 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false

private theorem ec41470_3772_1_65 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_60 p).1

private theorem ec41470_3772_1_75 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec41470_3772_1_87 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec41470_3772_1_64 (nat_lit 0)

private theorem ec41470_3772_1_105 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_3 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_3 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_3 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_3 p) → @LE.le Real Real.instLE (ec41470_3772_1_3 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_3772_1_3 p)

private theorem ec41470_3772_1_111 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3772_1_61 p r).2.2.1

private theorem ec41470_3772_1_140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_60 p).2.2.2.2.1

private theorem ec41470_3772_1_145 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec41470_3772_1_87 (nat_lit 1)

private theorem ec41470_3772_1_186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_117 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_117 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_117 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_117 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_117 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_117 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_117 p) → @LE.le Real Real.instLE (ec41470_3772_1_117 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_117 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_3772_1_117 p)

private theorem ec41470_3772_1_192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3772_1_101 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_101 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_101 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3772_1_101 p))) (And (@LT.lt Real Real.instLT (ec41470_3772_1_101 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3772_1_101 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_101 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3772_1_101 p))) (@LE.le Real Real.instLE (ec41470_3772_1_101 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3772_1_101 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3772_1_101 p)

private theorem ec41470_3772_1_200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3772_1_101 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_101 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_192 p).1

private theorem ec41470_3772_1_201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_101 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3772_1_101 p))) (And (@LT.lt Real Real.instLT (ec41470_3772_1_101 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3772_1_101 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_101 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3772_1_101 p))) (@LE.le Real Real.instLE (ec41470_3772_1_101 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3772_1_101 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_192 p).2

private theorem ec41470_3772_1_218 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

private theorem ec41470_3772_1_229 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 16) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 16) (nat_lit 4) (nat_lit 2) ((by decide +kernel))

private theorem ec41470_3772_1_254 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3772_1_173) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec41470_3772_1_173

private theorem ec41470_3772_1_259 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3772_1_173) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec41470_3772_1_173 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec41470_3772_1_173

private theorem ec41470_3772_1_265 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) ec41470_3772_1_158) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_3772_1_158 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_158 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec41470_3772_1_158

private theorem ec41470_3772_1_274 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) ec41470_3772_1_158) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_3772_1_158 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_3772_1_158 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1382920) ec41470_3772_1_158 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_3772_1_158 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec41470_3772_1_158

private theorem ec41470_3772_1_280 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) ec41470_3772_1_158), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 s ec41470_3772_1_158 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec41470_3772_1_158

private theorem ec41470_3772_1_281 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) ec41470_3772_1_158) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_3772_1_158 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_158 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec41470_3772_1_158

private theorem ec41470_3772_1_294 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) ec41470_3772_1_158) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec41470_3772_1_158

private theorem ec41470_3772_1_303 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3772_1_173) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_173 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec41470_3772_1_173

private theorem ec41470_3772_1_304 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3772_1_173), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 s ec41470_3772_1_173 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec41470_3772_1_173

private theorem ec41470_3772_1_306 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3772_1_173) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_173 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec41470_3772_1_173

private theorem ec41470_3772_1_333 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) ec41470_3772_1_313) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec41470_3772_1_313

private theorem ec41470_3772_1_337 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) ec41470_3772_1_313) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3772_1_313 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_313 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec41470_3772_1_313

private theorem ec41470_3772_1_354 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) ec41470_3772_1_313) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3772_1_313 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3772_1_313 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 17874000) ec41470_3772_1_313 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3772_1_313 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec41470_3772_1_313

private theorem ec41470_3772_1_360 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) ec41470_3772_1_313), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 s ec41470_3772_1_313 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec41470_3772_1_313

private theorem ec41470_3772_1_363 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) ec41470_3772_1_313) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3772_1_313 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_313 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec41470_3772_1_313

private theorem ec41470_3772_1_414 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel))

private theorem ec41470_3772_1_416 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec41470_3772_1_420 :
    @LE.le Real Real.instLE ec41470_3772_1_228 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec41470_3772_1_228 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)

private theorem ec41470_3772_1_421 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec41470_3772_1_422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3772_1_82)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3772_1_82)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3772_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3772_1_82) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_75 p ec41470_3772_1_82 ((by decide +kernel))).2

private theorem ec41470_3772_1_423 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 7) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 719) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 7) (nat_lit 256) (nat_lit 718) (nat_lit 719) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec41470_3772_1_481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3772_1_82)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3772_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_422 p).2.1

private theorem ec41470_3772_1_482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_3 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) ec41470_3772_1_89)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) ec41470_3772_1_89)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3772_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_3 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_3 p) → @LE.le Real Real.instLE (ec41470_3772_1_3 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) ec41470_3772_1_89) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_105 p ec41470_3772_1_89 ((by decide +kernel))).2

private theorem ec41470_3772_1_483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_3 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) ec41470_3772_1_83)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) ec41470_3772_1_83)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3772_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_3 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_3 p) → @LE.le Real Real.instLE (ec41470_3772_1_3 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) ec41470_3772_1_83) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_105 p ec41470_3772_1_83 ((by decide +kernel))).2

private theorem ec41470_3772_1_488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) ec41470_3772_1_83)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3772_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_3 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_483 p).2.1

private theorem ec41470_3772_1_489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) ec41470_3772_1_89)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3772_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_3 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_482 p).2.1

private theorem ec41470_3772_1_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_101 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_101 p) ec41470_3772_1_81)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_101 p) ec41470_3772_1_81)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3772_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_101 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_101 p) → @LE.le Real Real.instLE (ec41470_3772_1_101 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_101 p) ec41470_3772_1_81) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_3772_1_101 p) ec41470_3772_1_81 ((by decide +kernel))).2

private theorem ec41470_3772_1_521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_117 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_117 p) ec41470_3772_1_104)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_117 p) ec41470_3772_1_104)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3772_1_104 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_117 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_117 p) → @LE.le Real Real.instLE (ec41470_3772_1_117 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_117 p) ec41470_3772_1_104) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_186 p ec41470_3772_1_104 ((by decide +kernel))).2

private theorem ec41470_3772_1_522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_3 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_117 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3772_1_3 p) (ec41470_3772_1_117 p) (ec41470_3772_1_140 p)

private theorem ec41470_3772_1_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_101 p) ec41470_3772_1_81)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3772_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_101 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_519 p).2.1

private theorem ec41470_3772_1_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_117 p) ec41470_3772_1_104)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3772_1_104 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_117 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_521 p).2.1

private theorem ec41470_3772_1_599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3772_1_593 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3772_1_593 p))) (ec41470_3772_1_593 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3772_1_593 p)

private theorem ec41470_3772_1_610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3772_1_595 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3772_1_595 p))) (ec41470_3772_1_595 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3772_1_595 p)

private theorem ec41470_3772_1_620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3772_1_595 p))) (ec41470_3772_1_595 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_610 p).2

private theorem ec41470_3772_1_621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3772_1_593 p))) (ec41470_3772_1_593 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_599 p).2

private theorem ec41470_3772_1_622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3772_1_595 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_610 p).1

private theorem ec41470_3772_1_623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3772_1_593 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_599 p).1

private theorem ec41470_3772_1_658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec41470_3772_1_558 p) (OAI.NumberTheory.ABC.Effective.Params.H p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec41470_3772_1_558 p) (ec41470_3772_1_65 p)

private theorem ec41470_3772_1_661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_558 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) (ec41470_3772_1_558 p) (ec41470_3772_1_65 p)

private theorem ec41470_3772_1_676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3772_1_564 (OAI.NumberTheory.ABC.Effective.Params.H p)) (OAI.NumberTheory.ABC.Effective.Params.H p) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_3772_1_564 (OAI.NumberTheory.ABC.Effective.Params.H p) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_3772_1_696 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_3772_1_564 ec41470_3772_1_113) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_3772_1_113) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_3772_1_113) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_3772_1_564 ec41470_3772_1_113 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_3772_1_710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3772_1_553 (ec41470_3772_1_117 p)) (ec41470_3772_1_117 p) Bool.false (nat_lit 16) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_3772_1_553 (ec41470_3772_1_117 p) Bool.false (nat_lit 16) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 16))

private theorem ec41470_3772_1_717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), (@LE.le Real Real.instLE (ec41470_3772_1_595 p) ec41470_3772_1_214 → False) → @LT.lt Real Real.instLT ec41470_3772_1_214 (ec41470_3772_1_595 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec41470_3772_1_595 p) ec41470_3772_1_214

private theorem ec41470_3772_1_747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3772_1_734 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_734 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_734 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3772_1_734 p))) (And (@LT.lt Real Real.instLT (ec41470_3772_1_734 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3772_1_734 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_734 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3772_1_734 p))) (@LE.le Real Real.instLE (ec41470_3772_1_734 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3772_1_734 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3772_1_734 p)

private theorem ec41470_3772_1_767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_734 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3772_1_734 p))) (And (@LT.lt Real Real.instLT (ec41470_3772_1_734 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3772_1_734 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_734 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3772_1_734 p))) (@LE.le Real Real.instLE (ec41470_3772_1_734 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3772_1_734 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_747 p).2

private theorem ec41470_3772_1_768 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3772_1_734 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_734 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_747 p).1

private theorem ec41470_3772_1_825 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_681 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_240 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_681 p) → @LT.lt Real Real.instLT (ec41470_3772_1_240 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3772_1_681 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_240 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3772_1_681 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3772_1_240 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_681 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_240 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_681 p) → @LE.le Real Real.instLE (ec41470_3772_1_240 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3772_1_681 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_240 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3772_1_681 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3772_1_240 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_681 p) → @LE.le Real Real.instLE (ec41470_3772_1_681 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_240 p) → @LE.le Real Real.instLE (ec41470_3772_1_240 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_681 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_240 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_681 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_240 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3772_1_681 p) (ec41470_3772_1_240 p)

private theorem ec41470_3772_1_826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_593 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_593 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_3772_1_593 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec41470_3772_1_101 p) ec41470_3772_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

private theorem ec41470_3772_1_827 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_595 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_595 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_3772_1_595 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec41470_3772_1_117 p) ec41470_3772_1_104 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1

private theorem ec41470_3772_1_838 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_8 p r) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_778 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_8 p r) → @LT.lt Real Real.instLT (ec41470_3772_1_778 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3772_1_8 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_778 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3772_1_8 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3772_1_778 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_8 p r) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_778 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_8 p r) → @LE.le Real Real.instLE (ec41470_3772_1_778 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3772_1_8 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_778 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3772_1_8 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3772_1_778 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_8 p r) → @LE.le Real Real.instLE (ec41470_3772_1_8 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_778 p) → @LE.le Real Real.instLE (ec41470_3772_1_778 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_8 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_778 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_8 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_778 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p)

private theorem ec41470_3772_1_842 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_728 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_728) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_158 d) :=
  ec41470_3772_1_281 ec41470_3772_1_728

private theorem ec41470_3772_1_846 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_728 ec41470_3772_1_158 ec41470_3772_1_728 :=
  ec41470_3772_1_280 ec41470_3772_1_728

private theorem ec41470_3772_1_849 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_728 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_728) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_158 d) :=
  ec41470_3772_1_265 ec41470_3772_1_728

private theorem ec41470_3772_1_850 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_728 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_728 d t :=
  ec41470_3772_1_294 ec41470_3772_1_728

private theorem ec41470_3772_1_851 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_681 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_240 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_681 p) → @LE.le Real Real.instLE (ec41470_3772_1_240 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3772_1_681 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_240 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3772_1_681 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3772_1_240 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_681 p) → @LE.le Real Real.instLE (ec41470_3772_1_681 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_240 p) → @LE.le Real Real.instLE (ec41470_3772_1_240 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_681 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_240 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_681 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_240 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_825 p).2.2.2.2

private theorem ec41470_3772_1_854 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_841 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_841 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3772_1_841

private theorem ec41470_3772_1_855 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_841 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3772_1_841

private theorem ec41470_3772_1_860 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_8 p r) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_778 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_8 p r) → @LE.le Real Real.instLE (ec41470_3772_1_778 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3772_1_8 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_778 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3772_1_8 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3772_1_778 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_8 p r) → @LE.le Real Real.instLE (ec41470_3772_1_8 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_778 p) → @LE.le Real Real.instLE (ec41470_3772_1_778 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_8 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_778 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_8 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_778 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3772_1_838 p r).2.2.2.2

private theorem ec41470_3772_1_873 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3772_1_841

private theorem ec41470_3772_1_879 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_580 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_579 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_580 p) → @LT.lt Real Real.instLT (ec41470_3772_1_579 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3772_1_580 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_579 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3772_1_580 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3772_1_579 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_580 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_579 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_580 p) → @LE.le Real Real.instLE (ec41470_3772_1_579 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3772_1_580 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_579 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3772_1_580 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3772_1_579 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_580 p) → @LE.le Real Real.instLE (ec41470_3772_1_580 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_579 p) → @LE.le Real Real.instLE (ec41470_3772_1_579 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_580 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_579 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_580 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_579 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3772_1_580 p) (ec41470_3772_1_579 p)

private theorem ec41470_3772_1_902 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_3772_1_122 ec41470_3772_1_815 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec41470_3772_1_122 ec41470_3772_1_815) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_122 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec41470_3772_1_122 ec41470_3772_1_815

private theorem ec41470_3772_1_907 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_3772_1_122 ec41470_3772_1_815 ec41470_3772_1_122 ec41470_3772_1_815 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec41470_3772_1_122 ec41470_3772_1_815

private theorem ec41470_3772_1_912 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_3772_1_122 ec41470_3772_1_815 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec41470_3772_1_122 ec41470_3772_1_815) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_122 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec41470_3772_1_122 ec41470_3772_1_815

private theorem ec41470_3772_1_921 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_908 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_908 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3772_1_908

private theorem ec41470_3772_1_925 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_908 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_908 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3772_1_908

private theorem ec41470_3772_1_941 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec41470_3772_1_106 (ec41470_3772_1_853 p) ec41470_3772_1_106 (ec41470_3772_1_853 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 44) ec41470_3772_1_106 (ec41470_3772_1_853 p)

private theorem ec41470_3772_1_942 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec41470_3772_1_106 (ec41470_3772_1_853 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec41470_3772_1_106 (ec41470_3772_1_853 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_106 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 44) ec41470_3772_1_106 (ec41470_3772_1_853 p)

private theorem ec41470_3772_1_950 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec41470_3772_1_106 (ec41470_3772_1_853 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec41470_3772_1_106 (ec41470_3772_1_853 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_106 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 44) ec41470_3772_1_106 (ec41470_3772_1_853 p)

private theorem ec41470_3772_1_954 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_948 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3772_1_948 p)

private theorem ec41470_3772_1_957 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_948 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_3772_1_948 p)

private theorem ec41470_3772_1_996 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec41470_3772_1_80 (ec41470_3772_1_937 p) ec41470_3772_1_80 (ec41470_3772_1_937 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 68) ec41470_3772_1_80 (ec41470_3772_1_937 p)

private theorem ec41470_3772_1_1002 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec41470_3772_1_80 (ec41470_3772_1_937 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec41470_3772_1_80 (ec41470_3772_1_937 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_80 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 68) ec41470_3772_1_80 (ec41470_3772_1_937 p)

private theorem ec41470_3772_1_1007 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec41470_3772_1_80 (ec41470_3772_1_937 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec41470_3772_1_80 (ec41470_3772_1_937 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_80 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 68) ec41470_3772_1_80 (ec41470_3772_1_937 p)

private theorem ec41470_3772_1_1015 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_609 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_3772_1_609 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_3772_1_59 p) (ec41470_3772_1_623 p)

private theorem ec41470_3772_1_1016 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1008 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_3772_1_1008 p)

private theorem ec41470_3772_1_1019 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1008 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3772_1_1008 p)

private theorem ec41470_3772_1_1023 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_901 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_901 d t :=
  ec41470_3772_1_333 ec41470_3772_1_901

private theorem ec41470_3772_1_1025 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_901 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_901) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_313 d) :=
  ec41470_3772_1_363 ec41470_3772_1_901

private theorem ec41470_3772_1_1029 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_901 ec41470_3772_1_313 ec41470_3772_1_901 :=
  ec41470_3772_1_360 ec41470_3772_1_901

private theorem ec41470_3772_1_1032 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_901 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_901) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_313 d) :=
  ec41470_3772_1_337 ec41470_3772_1_901

private theorem ec41470_3772_1_1036 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1030 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1030 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3772_1_1030

private theorem ec41470_3772_1_1038 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1030 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1030 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3772_1_1030

private theorem ec41470_3772_1_1040 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1030 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1030 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3772_1_1030

private theorem ec41470_3772_1_1044 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1030 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1030 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1030 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3772_1_1030

private theorem ec41470_3772_1_1045 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1030 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1030 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1030 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3772_1_1030

private theorem ec41470_3772_1_1047 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_602 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_101 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_3772_1_602 p) (ec41470_3772_1_101 p) (ec41470_3772_1_1 p) (ec41470_3772_1_622 p)

private theorem ec41470_3772_1_1048 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_101 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_602 p) (ec41470_3772_1_101 p) (ec41470_3772_1_622 p) (ec41470_3772_1_1 p)

private theorem ec41470_3772_1_1052 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951

private theorem ec41470_3772_1_1053 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_189 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956

private theorem ec41470_3772_1_1055 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956

private theorem ec41470_3772_1_1056 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_172 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951

private theorem ec41470_3772_1_1058 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956 ec41470_3772_1_189 ec41470_3772_1_956 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956

private theorem ec41470_3772_1_1059 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951 ec41470_3772_1_172 ec41470_3772_1_951 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951

private theorem ec41470_3772_1_1060 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_172 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951

private theorem ec41470_3772_1_1061 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_189 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956

private theorem ec41470_3772_1_1065 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1054 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1054 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3772_1_1054

private theorem ec41470_3772_1_1066 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1054 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1054 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3772_1_1054

private theorem ec41470_3772_1_1067 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1050 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1050 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3772_1_1050

private theorem ec41470_3772_1_1068 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1050 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1050 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3772_1_1050

private theorem ec41470_3772_1_1069 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1050 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1050 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3772_1_1050

private theorem ec41470_3772_1_1081 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989

private theorem ec41470_3772_1_1082 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989

private theorem ec41470_3772_1_1085 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989 ec41470_3772_1_123 ec41470_3772_1_989 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989

private theorem ec41470_3772_1_1090 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_948 p) ec41470_3772_1_349 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_948 p) (Nat.mul (Nat.succ n) ec41470_3772_1_349) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3772_1_948 p) ec41470_3772_1_349

private theorem ec41470_3772_1_1101 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Neg.neg Real Real.instNeg (ec41470_3772_1_1092 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_1092 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule_q842 (ec41470_3772_1_1092 p)

private theorem ec41470_3772_1_1122 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1008 p) ec41470_3772_1_260 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1008 p) (Nat.mul (Nat.succ n) ec41470_3772_1_260) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3772_1_1008 p) ec41470_3772_1_260

private theorem ec41470_3772_1_1123 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_3772_1_195 (ec41470_3772_1_1014 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_3772_1_195 (ec41470_3772_1_1014 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec41470_3772_1_195 (ec41470_3772_1_1014 p)

private theorem ec41470_3772_1_1128 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_3772_1_195 (ec41470_3772_1_1014 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec41470_3772_1_195 (ec41470_3772_1_1014 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_195 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec41470_3772_1_195 (ec41470_3772_1_1014 p)

private theorem ec41470_3772_1_1129 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_3772_1_195 (ec41470_3772_1_1014 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec41470_3772_1_195 (ec41470_3772_1_1014 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_195 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec41470_3772_1_195 (ec41470_3772_1_1014 p)

private theorem ec41470_3772_1_1130 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_3772_1_195 (ec41470_3772_1_1014 p) ec41470_3772_1_195 (ec41470_3772_1_1014 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec41470_3772_1_195 (ec41470_3772_1_1014 p)

private theorem ec41470_3772_1_1137 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1118 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1118 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3772_1_1118 p)

private theorem ec41470_3772_1_1139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1118 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1118 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3772_1_1118 p)

private theorem ec41470_3772_1_1141 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1118 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1118 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3772_1_1118 p)

private theorem ec41470_3772_1_1181 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_3772_1_797) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec41470_3772_1_797 Bool.false (nat_lit 10000000000) (nat_lit 1) ec41470_3772_1_696

private theorem ec41470_3772_1_1210 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1030 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_128) ec41470_3772_1_387 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1030 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3772_1_128)) (Nat.mul n ec41470_3772_1_387) :=
  ec41470_3772_1_1036 ec41470_3772_1_128 ec41470_3772_1_387

private theorem ec41470_3772_1_1216 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 ec41470_3772_1_1148 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 ec41470_3772_1_1148 d t :=
  ec41470_3772_1_254 ec41470_3772_1_1148

private theorem ec41470_3772_1_1217 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 ec41470_3772_1_1148 ec41470_3772_1_173 ec41470_3772_1_1148 :=
  ec41470_3772_1_304 ec41470_3772_1_1148

private theorem ec41470_3772_1_1219 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 ec41470_3772_1_1148 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 ec41470_3772_1_1148) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_173 d) :=
  ec41470_3772_1_306 ec41470_3772_1_1148

private theorem ec41470_3772_1_1220 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 ec41470_3772_1_1148 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 ec41470_3772_1_1148) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_173 d) :=
  ec41470_3772_1_303 ec41470_3772_1_1148

private theorem ec41470_3772_1_1226 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1218 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1218 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3772_1_1218

private theorem ec41470_3772_1_1231 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1218 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1218 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3772_1_1218

private theorem ec41470_3772_1_1234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1168 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1168 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_254 (ec41470_3772_1_1168 p)

private theorem ec41470_3772_1_1245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1168 p) ec41470_3772_1_173 (ec41470_3772_1_1168 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_304 (ec41470_3772_1_1168 p)

private theorem ec41470_3772_1_1250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1168 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1168 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_173 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_306 (ec41470_3772_1_1168 p)

private theorem ec41470_3772_1_1251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1168 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1168 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_173 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_303 (ec41470_3772_1_1168 p)

private theorem ec41470_3772_1_1256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1235 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1235 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3772_1_1235 p)

private theorem ec41470_3772_1_1257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1235 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1235 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3772_1_1235 p)

private theorem ec41470_3772_1_1274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_948 p) ec41470_3772_1_484 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_948 p) ec41470_3772_1_556 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_948 p) (Nat.add ec41470_3772_1_484 ec41470_3772_1_556) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3772_1_948 p) ec41470_3772_1_484 ec41470_3772_1_556

private theorem ec41470_3772_1_1295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1008 p) ec41470_3772_1_419 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1008 p) ec41470_3772_1_562 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1008 p) (Nat.add ec41470_3772_1_419 ec41470_3772_1_562) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3772_1_1008 p) ec41470_3772_1_419 ec41470_3772_1_562

private theorem ec41470_3772_1_1318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3772_1_1301 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3772_1_1301 p))) (ec41470_3772_1_1301 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3772_1_1301 p)

private theorem ec41470_3772_1_1322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3772_1_1301 p))) (ec41470_3772_1_1301 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_1318 p).2

private theorem ec41470_3772_1_1323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3772_1_1301 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_1318 p).1

private theorem ec41470_3772_1_1341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1118 p) ec41470_3772_1_637 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1118 p) (Nat.mul (Nat.succ (nat_lit 299)) ec41470_3772_1_637) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1141 p ec41470_3772_1_637 Bool.true (nat_lit 299)

private theorem ec41470_3772_1_1363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3772_1_253 (ec41470_3772_1_1296 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec41470_3772_1_253 (ec41470_3772_1_1296 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_253 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17763960) ec41470_3772_1_253 (ec41470_3772_1_1296 p)

private theorem ec41470_3772_1_1364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3772_1_253 (ec41470_3772_1_1296 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec41470_3772_1_253 (ec41470_3772_1_1296 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_253 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17763960) ec41470_3772_1_253 (ec41470_3772_1_1296 p)

private theorem ec41470_3772_1_1365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3772_1_253 (ec41470_3772_1_1296 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3772_1_253 (ec41470_3772_1_1296 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17763960) ec41470_3772_1_253 (ec41470_3772_1_1296 p)

private theorem ec41470_3772_1_1366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3772_1_253 (ec41470_3772_1_1296 p) ec41470_3772_1_253 (ec41470_3772_1_1296 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17763960) ec41470_3772_1_253 (ec41470_3772_1_1296 p)

private theorem ec41470_3772_1_1368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1367 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1367 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3772_1_1367 p)

private theorem ec41470_3772_1_1371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1367 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1367 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3772_1_1367 p)

private theorem ec41470_3772_1_1375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1367 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1367 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1367 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3772_1_1367 p)

private theorem ec41470_3772_1_1376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1367 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1367 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1367 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3772_1_1367 p)

private theorem ec41470_3772_1_1378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1367 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1367 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3772_1_1367 p)

private theorem ec41470_3772_1_1424 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_728 ec41470_3772_1_114 ec41470_3772_1_582 :=
  ec41470_3772_1_850 ec41470_3772_1_114 ec41470_3772_1_69 ec41470_3772_1_582 ec41470_3772_1_846

private theorem ec41470_3772_1_1458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.H p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_558 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec41470_3772_1_422 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_609 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_3772_1_623 p) (ec41470_3772_1_59 p))) (ec41470_3772_1_658 p)

private theorem ec41470_3772_1_1472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), @LT.lt Real Real.instLT (ec41470_3772_1_1462 p) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_1462 p) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_1462 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec41470_3772_1_1462 p)

private theorem ec41470_3772_1_1486 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_3772_1_122 ec41470_3772_1_815 ec41470_3772_1_49 ec41470_3772_1_345 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec41470_3772_1_122 ec41470_3772_1_815 ec41470_3772_1_49 ec41470_3772_1_587 ec41470_3772_1_345 ec41470_3772_1_907

private theorem ec41470_3772_1_1489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1118 p) ec41470_3772_1_682 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1118 p) ec41470_3772_1_713 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1118 p) (Nat.add ec41470_3772_1_682 ec41470_3772_1_713) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3772_1_1118 p) ec41470_3772_1_682 ec41470_3772_1_713 Bool.true Bool.false

private theorem ec41470_3772_1_1514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1367 p) ec41470_3772_1_763 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1367 p) (Nat.mul (Nat.succ (nat_lit 9)) ec41470_3772_1_763) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1371 p ec41470_3772_1_763 Bool.true (nat_lit 9)

private theorem ec41470_3772_1_1515 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1218 ec41470_3772_1_668 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1218 ec41470_3772_1_689 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1218 (Nat.add ec41470_3772_1_668 ec41470_3772_1_689) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3772_1_1218 ec41470_3772_1_668 ec41470_3772_1_689 Bool.true Bool.false

private theorem ec41470_3772_1_1516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec41470_3772_1_106 (ec41470_3772_1_853 p) ec41470_3772_1_53 (ec41470_3772_1_754 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 44) ec41470_3772_1_106 (ec41470_3772_1_853 p) ec41470_3772_1_53 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec41470_3772_1_754 p) (ec41470_3772_1_941 p)

private theorem ec41470_3772_1_1517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec41470_3772_1_106 (ec41470_3772_1_853 p)) (OAI.NumberTheory.ABC.Effective.Params.H p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_106 ec41470_3772_1_53) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_942 p ec41470_3772_1_53 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec41470_3772_1_754 p) (ec41470_3772_1_941 p)

private theorem ec41470_3772_1_1527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1235 p) ec41470_3772_1_668 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1235 p) ec41470_3772_1_689 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1235 p) (Nat.add ec41470_3772_1_668 ec41470_3772_1_689) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3772_1_1235 p) ec41470_3772_1_668 ec41470_3772_1_689 Bool.true Bool.false

private theorem ec41470_3772_1_1536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_1320 p) ec41470_3772_1_596) (ec41470_3772_1_1320 p) Bool.false (nat_lit 1) (nat_lit 7) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right_q842 (ec41470_3772_1_1320 p) ec41470_3772_1_596 Bool.false (nat_lit 1) (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv_q842 ec41470_3772_1_565 Bool.false (nat_lit 7) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 7)))

private theorem ec41470_3772_1_1563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec41470_3772_1_80 (ec41470_3772_1_937 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_734 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_80 ec41470_3772_1_21) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1002 p ec41470_3772_1_21 (ec41470_3772_1_734 p) (ec41470_3772_1_324 p) (ec41470_3772_1_996 p)

private theorem ec41470_3772_1_1566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec41470_3772_1_80 (ec41470_3772_1_937 p) ec41470_3772_1_21 (ec41470_3772_1_324 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 68) ec41470_3772_1_80 (ec41470_3772_1_937 p) ec41470_3772_1_21 (ec41470_3772_1_734 p) (ec41470_3772_1_324 p) (ec41470_3772_1_996 p)

private theorem ec41470_3772_1_1570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1367 p) ec41470_3772_1_798 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1367 p) ec41470_3772_1_524 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1367 p) (Nat.add ec41470_3772_1_798 ec41470_3772_1_524) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1375 p ec41470_3772_1_798 ec41470_3772_1_524 Bool.true Bool.true

private theorem ec41470_3772_1_1575 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_901 ec41470_3772_1_184 ec41470_3772_1_727 :=
  ec41470_3772_1_1023 ec41470_3772_1_184 ec41470_3772_1_73 ec41470_3772_1_727 ec41470_3772_1_1029

private theorem ec41470_3772_1_1603 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951 ec41470_3772_1_94 ec41470_3772_1_809 :=
  ec41470_3772_1_1052 ec41470_3772_1_94 ec41470_3772_1_69 ec41470_3772_1_809 ec41470_3772_1_1059

private theorem ec41470_3772_1_1604 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956 ec41470_3772_1_116 ec41470_3772_1_806 :=
  ec41470_3772_1_1055 ec41470_3772_1_116 ec41470_3772_1_73 ec41470_3772_1_806 ec41470_3772_1_1058

private theorem ec41470_3772_1_1629 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_728 ec41470_3772_1_51 ec41470_3772_1_336 :=
  ec41470_3772_1_850 ec41470_3772_1_51 ec41470_3772_1_62 ec41470_3772_1_336 ec41470_3772_1_1424

private theorem ec41470_3772_1_1630 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989 ec41470_3772_1_0 ec41470_3772_1_342 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989 ec41470_3772_1_0 ec41470_3772_1_797 ec41470_3772_1_342 ec41470_3772_1_1085

private theorem ec41470_3772_1_1664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_3772_1_195 (ec41470_3772_1_1014 p) ec41470_3772_1_100 (ec41470_3772_1_605 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1123 p ec41470_3772_1_100 (ec41470_3772_1_624 p) (ec41470_3772_1_605 p) (ec41470_3772_1_1130 p)

private theorem ec41470_3772_1_1673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_681 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3772_1_681 p) (OAI.NumberTheory.ABC.Effective.Params.H p) Bool.false (nat_lit 10) (nat_lit 1) (ec41470_3772_1_676 p) ((by decide +kernel))).1 (ec41470_3772_1_1458 p)

private theorem ec41470_3772_1_1725 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec41470_3772_1_106 (ec41470_3772_1_853 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_681 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_106 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_950 p (nat_lit 1) (ec41470_3772_1_681 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec41470_3772_1_1516 p)

private theorem ec41470_3772_1_1729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec41470_3772_1_80 (ec41470_3772_1_937 p)) (ec41470_3772_1_117 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_80 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1007 p (nat_lit 1) (ec41470_3772_1_117 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) (ec41470_3772_1_1566 p)

private theorem ec41470_3772_1_1730 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 ec41470_3772_1_1148 ec41470_3772_1_109 ec41470_3772_1_1017 :=
  ec41470_3772_1_1216 ec41470_3772_1_109 ec41470_3772_1_71 ec41470_3772_1_1017 ec41470_3772_1_1217

private theorem ec41470_3772_1_1746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1168 p) ec41470_3772_1_109 (ec41470_3772_1_600 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1234 p ec41470_3772_1_109 ec41470_3772_1_817 (ec41470_3772_1_600 p) (ec41470_3772_1_1245 p)

private theorem ec41470_3772_1_1750 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec41470_3772_1_95 (ec41470_3772_1_1739 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec41470_3772_1_95 (ec41470_3772_1_1739 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_95 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 32) ec41470_3772_1_95 (ec41470_3772_1_1739 p)

private theorem ec41470_3772_1_1752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec41470_3772_1_95 (ec41470_3772_1_1739 p) ec41470_3772_1_95 (ec41470_3772_1_1739 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 32) ec41470_3772_1_95 (ec41470_3772_1_1739 p)

private theorem ec41470_3772_1_1755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec41470_3772_1_95 (ec41470_3772_1_1739 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec41470_3772_1_95 (ec41470_3772_1_1739 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_95 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 32) ec41470_3772_1_95 (ec41470_3772_1_1739 p)

private theorem ec41470_3772_1_1763 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_901 ec41470_3772_1_99 ec41470_3772_1_577 :=
  ec41470_3772_1_1023 ec41470_3772_1_99 ec41470_3772_1_62 ec41470_3772_1_577 ec41470_3772_1_1575

private theorem ec41470_3772_1_1777 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951 ec41470_3772_1_24 ec41470_3772_1_357 :=
  ec41470_3772_1_1052 ec41470_3772_1_24 ec41470_3772_1_587 ec41470_3772_1_357 ec41470_3772_1_1603

private theorem ec41470_3772_1_1778 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956 ec41470_3772_1_42 ec41470_3772_1_404 :=
  ec41470_3772_1_1055 ec41470_3772_1_42 ec41470_3772_1_587 ec41470_3772_1_404 ec41470_3772_1_1604

private theorem ec41470_3772_1_1792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_3772_1_195 (ec41470_3772_1_1014 p) ec41470_3772_1_36 ec41470_3772_1_361 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1123 p ec41470_3772_1_36 (ec41470_3772_1_180 p) ec41470_3772_1_361 (ec41470_3772_1_1664 p)

private theorem ec41470_3772_1_1804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3772_1_253 (ec41470_3772_1_1296 p) ec41470_3772_1_165 ec41470_3772_1_987 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1365 p ec41470_3772_1_165 (ec41470_3772_1_624 p) ec41470_3772_1_987 (ec41470_3772_1_1366 p)

private theorem ec41470_3772_1_1817 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_901 ec41470_3772_1_7 ec41470_3772_1_338 :=
  ec41470_3772_1_1023 ec41470_3772_1_7 ec41470_3772_1_71 ec41470_3772_1_338 ec41470_3772_1_1763

private theorem ec41470_3772_1_1827 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1168 p) ec41470_3772_1_12 ec41470_3772_1_332 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1234 p ec41470_3772_1_12 (ec41470_3772_1_180 p) ec41470_3772_1_332 (ec41470_3772_1_1746 p)

private theorem ec41470_3772_1_1837 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 ec41470_3772_1_1148 ec41470_3772_1_12 ec41470_3772_1_332 :=
  ec41470_3772_1_1216 ec41470_3772_1_12 ec41470_3772_1_817 ec41470_3772_1_332 ec41470_3772_1_1730

private theorem ec41470_3772_1_1852 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_901) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_313 (nat_lit 1)) :=
  ec41470_3772_1_1025 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec41470_3772_1_1817

private theorem ec41470_3772_1_1874 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3772_1_253 (ec41470_3772_1_1296 p) ec41470_3772_1_85 ec41470_3772_1_628 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1365 p ec41470_3772_1_85 ec41470_3772_1_587 ec41470_3772_1_628 (ec41470_3772_1_1804 p)

private theorem ec41470_3772_1_1880 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_1462 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_1320 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 7))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3772_1_1462 p) (ec41470_3772_1_1320 p) Bool.false (nat_lit 1) (nat_lit 7) (ec41470_3772_1_1536 p) ((by decide +kernel))).1 (ec41470_3772_1_1323 p)

private theorem ec41470_3772_1_1923 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3772_1_253 (ec41470_3772_1_1296 p) ec41470_3772_1_54 ec41470_3772_1_328 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1365 p ec41470_3772_1_54 ec41470_3772_1_228 ec41470_3772_1_328 (ec41470_3772_1_1874 p)

private theorem ec41470_3772_1_1928 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_948 p) (Nat.add ec41470_3772_1_383 ec41470_3772_1_178) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3772_1_948 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.ABC.Effective.Params.H p)) (ec41470_3772_1_681 p) ec41470_3772_1_383 ec41470_3772_1_178 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3772_1_948 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ec41470_3772_1_300 (nat_lit 10) (ec41470_3772_1_950 p ec41470_3772_1_53 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec41470_3772_1_754 p) (ec41470_3772_1_941 p))) (ec41470_3772_1_942 p (nat_lit 1) (ec41470_3772_1_681 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec41470_3772_1_1516 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3772_1_681 p) (OAI.NumberTheory.ABC.Effective.Params.H p) Bool.false (nat_lit 10) (nat_lit 0) (ec41470_3772_1_676 p))

private theorem ec41470_3772_1_1934 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1008 p) (Nat.add ec41470_3772_1_258 ec41470_3772_1_243) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3772_1_1008 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec41470_3772_1_117 p)) (ec41470_3772_1_734 p) ec41470_3772_1_258 ec41470_3772_1_243 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3772_1_1008 p) (ec41470_3772_1_117 p) ec41470_3772_1_161 (nat_lit 16) (ec41470_3772_1_1002 p (nat_lit 1) (ec41470_3772_1_117 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) (ec41470_3772_1_1566 p))) (ec41470_3772_1_1007 p ec41470_3772_1_21 (ec41470_3772_1_734 p) (ec41470_3772_1_324 p) (ec41470_3772_1_996 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3772_1_734 p) (ec41470_3772_1_117 p) Bool.false (nat_lit 16) (nat_lit 0) (ec41470_3772_1_710 p))

private theorem ec41470_3772_1_1944 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec41470_3772_1_253 (ec41470_3772_1_1296 p)) ec41470_3772_1_128 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_253 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1363 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec41470_3772_1_1923 p)

private theorem ec41470_3772_1_1946 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec41470_3772_1_95 (ec41470_3772_1_1739 p) ec41470_3772_1_31 (ec41470_3772_1_1482 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 32) ec41470_3772_1_95 (ec41470_3772_1_1739 p) ec41470_3772_1_31 (ec41470_3772_1_1320 p) (ec41470_3772_1_1482 p) (ec41470_3772_1_1752 p)

private theorem ec41470_3772_1_1977 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1118 p) (Nat.mul (Nat.succ (nat_lit 255)) ec41470_3772_1_674) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1141 p ec41470_3772_1_674 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3772_1_1118 p) (ec41470_3772_1_275 p) (ec41470_3772_1_624 p) ec41470_3772_1_424 ec41470_3772_1_436 (ec41470_3772_1_1137 p (ec41470_3772_1_180 p) ec41470_3772_1_341 (nat_lit 300) (ec41470_3772_1_1129 p ec41470_3772_1_36 (ec41470_3772_1_180 p) ec41470_3772_1_361 (ec41470_3772_1_1664 p))) (ec41470_3772_1_1128 p ec41470_3772_1_100 (ec41470_3772_1_624 p) (ec41470_3772_1_605 p) (ec41470_3772_1_1130 p)) (ec41470_3772_1_526 p))

private theorem ec41470_3772_1_1996 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1218 (Nat.mul (Nat.succ (nat_lit 255)) ec41470_3772_1_648) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3772_1_1218 ec41470_3772_1_648 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3772_1_1218 ec41470_3772_1_71 ec41470_3772_1_817 ec41470_3772_1_445 ec41470_3772_1_384 (ec41470_3772_1_1219 ec41470_3772_1_109 ec41470_3772_1_71 ec41470_3772_1_1017 ec41470_3772_1_1217) (ec41470_3772_1_1220 ec41470_3772_1_12 ec41470_3772_1_817 ec41470_3772_1_332 ec41470_3772_1_1730) ec41470_3772_1_1181)

private theorem ec41470_3772_1_1999 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3772_1_220 (ec41470_3772_1_315 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1118 p) (Nat.add ec41470_3772_1_374 ec41470_3772_1_460) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3772_1_1118 p) ec41470_3772_1_220 (ec41470_3772_1_315 p) ec41470_3772_1_374 ec41470_3772_1_460 (ec41470_3772_1_1137 p ec41470_3772_1_128 ec41470_3772_1_256 (nat_lit 5865) (ec41470_3772_1_1129 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec41470_3772_1_1792 p))) (ec41470_3772_1_1139 p (ec41470_3772_1_180 p) ec41470_3772_1_397 (nat_lit 256) (ec41470_3772_1_1128 p ec41470_3772_1_36 (ec41470_3772_1_180 p) ec41470_3772_1_361 (ec41470_3772_1_1664 p)))

private theorem ec41470_3772_1_2000 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec41470_3772_1_195 (ec41470_3772_1_1014 p)) (Nat.add ec41470_3772_1_682 ec41470_3772_1_713) Bool.true → @LT.lt Real Real.instLT ec41470_3772_1_217 (ec41470_3772_1_660 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec41470_3772_1_195 (ec41470_3772_1_1014 p) (Nat.add ec41470_3772_1_682 ec41470_3772_1_713) ec41470_3772_1_217 (ec41470_3772_1_660 p) (Nat.mul (nat_lit 439875) ec41470_3772_1_267) (Nat.mul (nat_lit 64) ec41470_3772_1_468) (ec41470_3772_1_1139 p ec41470_3772_1_128 ec41470_3772_1_267 (nat_lit 439875) (ec41470_3772_1_1128 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec41470_3772_1_1792 p))) (ec41470_3772_1_1137 p (ec41470_3772_1_624 p) ec41470_3772_1_468 (nat_lit 64) (ec41470_3772_1_1129 p ec41470_3772_1_100 (ec41470_3772_1_624 p) (ec41470_3772_1_605 p) (ec41470_3772_1_1130 p))) (nat_lit 3) ((by decide +kernel))

private theorem ec41470_3772_1_2010 :
    @LT.lt Real Real.instLT ec41470_3772_1_220 ec41470_3772_1_137 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1218 (Nat.add ec41470_3772_1_350 ec41470_3772_1_496) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3772_1_1218 ec41470_3772_1_220 ec41470_3772_1_137 ec41470_3772_1_350 ec41470_3772_1_496 (ec41470_3772_1_1226 ec41470_3772_1_128 ec41470_3772_1_252 (nat_lit 5865) (ec41470_3772_1_1219 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec41470_3772_1_1837)) (ec41470_3772_1_1231 ec41470_3772_1_71 ec41470_3772_1_430 (nat_lit 256) (ec41470_3772_1_1220 ec41470_3772_1_109 ec41470_3772_1_71 ec41470_3772_1_1017 ec41470_3772_1_1217))

private theorem ec41470_3772_1_2028 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1367 p) (Nat.mul (Nat.succ (nat_lit 4370077)) ec41470_3772_1_455) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1371 p ec41470_3772_1_455 Bool.true (nat_lit 4370077) (ec41470_3772_1_1376 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_128 (nat_lit 0) ec41470_3772_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3772_1_1367 p)) (ec41470_3772_1_1944 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)

private theorem ec41470_3772_1_2031 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3772_1_220 ec41470_3772_1_844 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1235 p) (Nat.add ec41470_3772_1_350 ec41470_3772_1_496) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3772_1_1235 p) ec41470_3772_1_220 ec41470_3772_1_844 ec41470_3772_1_350 ec41470_3772_1_496 (ec41470_3772_1_1257 p ec41470_3772_1_128 ec41470_3772_1_252 (nat_lit 5865) (ec41470_3772_1_1250 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec41470_3772_1_1827 p))) (ec41470_3772_1_1256 p ec41470_3772_1_817 ec41470_3772_1_430 (nat_lit 256) (ec41470_3772_1_1251 p ec41470_3772_1_109 ec41470_3772_1_817 (ec41470_3772_1_600 p) (ec41470_3772_1_1245 p)))

private theorem ec41470_3772_1_2052 :
    @LT.lt Real Real.instLT ec41470_3772_1_614 ec41470_3772_1_223 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec41470_3772_1_122 ec41470_3772_1_815 (Nat.add ec41470_3772_1_392 ec41470_3772_1_276) ec41470_3772_1_614 ec41470_3772_1_223 (Nat.mul (nat_lit 10) ec41470_3772_1_272) (Nat.mul (nat_lit 7) ec41470_3772_1_185) (ec41470_3772_1_925 ec41470_3772_1_587 ec41470_3772_1_272 (nat_lit 10) (ec41470_3772_1_902 ec41470_3772_1_49 ec41470_3772_1_587 ec41470_3772_1_345 ec41470_3772_1_907)) (ec41470_3772_1_921 ec41470_3772_1_128 ec41470_3772_1_185 (nat_lit 7) (ec41470_3772_1_912 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec41470_3772_1_1486)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3772_1_908 ec41470_3772_1_606 ec41470_3772_1_208 ec41470_3772_1_392 ec41470_3772_1_276 (ec41470_3772_1_921 ec41470_3772_1_587 ec41470_3772_1_248 (nat_lit 100) (ec41470_3772_1_912 ec41470_3772_1_49 ec41470_3772_1_587 ec41470_3772_1_345 ec41470_3772_1_907)) (ec41470_3772_1_925 ec41470_3772_1_128 ec41470_3772_1_190 (nat_lit 70) (ec41470_3772_1_902 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec41470_3772_1_1486)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2)

private theorem ec41470_3772_1_2054 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1168 p)) ec41470_3772_1_1043 Bool.true → @LT.lt Real Real.instLT ec41470_3772_1_220 (ec41470_3772_1_315 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_259 (ec41470_3772_1_1168 p) ec41470_3772_1_1043 ec41470_3772_1_220 (ec41470_3772_1_315 p) ec41470_3772_1_375 ec41470_3772_1_479 (ec41470_3772_1_1256 p ec41470_3772_1_128 ec41470_3772_1_283 (nat_lit 5865) (ec41470_3772_1_1251 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec41470_3772_1_1827 p))) (ec41470_3772_1_1257 p (ec41470_3772_1_180 p) ec41470_3772_1_364 (nat_lit 256) (ec41470_3772_1_1250 p ec41470_3772_1_12 (ec41470_3772_1_180 p) ec41470_3772_1_332 (ec41470_3772_1_1746 p))) (nat_lit 0) ((by decide +kernel))

private theorem ec41470_3772_1_2061 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 ec41470_3772_1_1148) ec41470_3772_1_1043 Bool.true → @LT.lt Real Real.instLT ec41470_3772_1_220 ec41470_3772_1_844 :=
  ec41470_3772_1_259 ec41470_3772_1_1148 ec41470_3772_1_1043 ec41470_3772_1_220 ec41470_3772_1_844 ec41470_3772_1_375 ec41470_3772_1_479 (ec41470_3772_1_1231 ec41470_3772_1_128 ec41470_3772_1_283 (nat_lit 5865) (ec41470_3772_1_1220 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec41470_3772_1_1837)) (ec41470_3772_1_1226 ec41470_3772_1_817 ec41470_3772_1_364 (nat_lit 256) (ec41470_3772_1_1219 ec41470_3772_1_12 ec41470_3772_1_817 ec41470_3772_1_332 ec41470_3772_1_1730)) (nat_lit 0) ((by decide +kernel))

private theorem ec41470_3772_1_2070 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3772_1_217 (ec41470_3772_1_660 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1367 p) (Nat.add ec41470_3772_1_425 ec41470_3772_1_557) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1376 p ec41470_3772_1_217 (ec41470_3772_1_660 p) ec41470_3772_1_425 ec41470_3772_1_557 (ec41470_3772_1_1368 p ec41470_3772_1_128 ec41470_3772_1_381 (nat_lit 439875) (ec41470_3772_1_1364 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec41470_3772_1_1923 p))) (ec41470_3772_1_1378 p (ec41470_3772_1_624 p) ec41470_3772_1_536 (nat_lit 64) (ec41470_3772_1_1363 p ec41470_3772_1_165 (ec41470_3772_1_624 p) ec41470_3772_1_987 (ec41470_3772_1_1366 p)))

private theorem ec41470_3772_1_2074 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 237684487542430331162693712851077693440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237684487542430331162693712851077693440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 237684487542430331162693712851077693440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)

private theorem ec41470_3772_1_2075 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 237684487542430331162693712851077693440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237684487542430331162693712851077693440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 237684487542430331162693712851077693440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)

private theorem ec41470_3772_1_2076 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 237684487542430331162693712851077693440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237684487542430331162693712851077693440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 237684487542430331162693712851077693440) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)

private theorem ec41470_3772_1_2078 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)

private theorem ec41470_3772_1_2079 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec41470_3772_1_2077 p r)

private theorem ec41470_3772_1_2080 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3772_1_2077 p r)

private theorem ec41470_3772_1_2081 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3772_1_2077 p r)

private theorem ec41470_3772_1_2082 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3772_1_2077 p r)

private theorem ec41470_3772_1_2083 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_3772_1_2077 p r)

private theorem ec41470_3772_1_2084 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3772_1_2077 p r)

private theorem ec41470_3772_1_2085 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_3772_1_2077 p r)

private theorem ec41470_3772_1_2086 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3772_1_2077 p r)

private theorem ec41470_3772_1_2087 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_3772_1_2077 p r)

private theorem ec41470_3772_1_2088 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3772_1_2077 p r)

private theorem ec41470_3772_1_2089 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3772_1_2077 p r)

private theorem ec41470_3772_1_2092 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) ec41470_3772_1_128 ec41470_3772_1_1072 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3772_1_128) (Nat.mul n ec41470_3772_1_1072) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2088 p r ec41470_3772_1_128 ec41470_3772_1_1072

private theorem ec41470_3772_1_2094 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_587) ec41470_3772_1_1133 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3772_1_587)) (Nat.mul n ec41470_3772_1_1133) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2089 p r ec41470_3772_1_587 ec41470_3772_1_1133

private theorem ec41470_3772_1_2095 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_118 p) ec41470_3772_1_1292 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec41470_3772_1_118 p)) (Nat.mul n ec41470_3772_1_1292) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2088 p r (ec41470_3772_1_118 p) ec41470_3772_1_1292

private theorem ec41470_3772_1_2096 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_825 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 44) ec41470_3772_1_106 (ec41470_3772_1_853 p) ec41470_3772_1_770 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_681 p) (nat_lit 0) ec41470_3772_1_181 (ec41470_3772_1_957 p) (ec41470_3772_1_1725 p) (nat_lit 0) ((by decide +kernel)) (ec41470_3772_1_1274 p Bool.true Bool.false (ec41470_3772_1_1090 p Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3772_1_948 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.H p) (nat_lit 0) ec41470_3772_1_257 (ec41470_3772_1_954 p) (ec41470_3772_1_1517 p) (ec41470_3772_1_1458 p))) (ec41470_3772_1_1928 p))) ((ec41470_3772_1_201 p).1 (ec41470_3772_1_1048 p))

private theorem ec41470_3772_1_2098 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_797 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989 (Nat.add ec41470_3772_1_413 ec41470_3772_1_567) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_797 (nat_lit 0) (ec41470_3772_1_144 ec41470_3772_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_3772_1_1094) (ec41470_3772_1_1081 ec41470_3772_1_0 ec41470_3772_1_797 ec41470_3772_1_342 ec41470_3772_1_1085) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3772_1_1094 ec41470_3772_1_413 ec41470_3772_1_567 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3772_1_1094 ec41470_3772_1_250 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3772_1_1094 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_128 (nat_lit 0) ec41470_3772_1_154 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_3772_1_1094) (ec41470_3772_1_1082 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_3772_1_1630) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3772_1_1094 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_3772_1_128) ec41470_3772_1_797 ec41470_3772_1_255 ec41470_3772_1_244 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3772_1_1094 ec41470_3772_1_128 ec41470_3772_1_166 (nat_lit 10000000000) (ec41470_3772_1_1081 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_3772_1_1630)) (ec41470_3772_1_1082 ec41470_3772_1_0 ec41470_3772_1_797 ec41470_3772_1_342 ec41470_3772_1_1085) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_3772_1_797 ec41470_3772_1_128 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_3772_1_696)))

private theorem ec41470_3772_1_2099 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_681 p) (ec41470_3772_1_240 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_681 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_240 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_851 p).2.2.2.2.2.2.1 (ec41470_3772_1_2096 p)

private theorem ec41470_3772_1_2100 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_888 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_8 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_3772_1_888 p) (ec41470_3772_1_8 p r) (ec41470_3772_1_111 p r) (ec41470_3772_1_2096 p)

private theorem ec41470_3772_1_2102 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_3772_1_797) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_117 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec41470_3772_1_797 (ec41470_3772_1_117 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec41470_3772_1_2098

private theorem ec41470_3772_1_2103 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_117 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_797 (ec41470_3772_1_117 p) ec41470_3772_1_2098 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec41470_3772_1_2106 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_3 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_117 p) (ec41470_3772_1_3 p) (ec41470_3772_1_2103 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3772_1_3 p) (ec41470_3772_1_117 p) (ec41470_3772_1_140 p))

private theorem ec41470_3772_1_2107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_734 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_117 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 16) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3772_1_734 p) (ec41470_3772_1_117 p) Bool.false (nat_lit 16) (nat_lit 1) (ec41470_3772_1_710 p) ((by decide +kernel))).1 (ec41470_3772_1_2103 p)

private theorem ec41470_3772_1_2108 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3772_1_742 (ec41470_3772_1_624 p) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec41470_3772_1_595 p) ec41470_3772_1_214 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec41470_3772_1_595 p) ec41470_3772_1_214) (ec41470_3772_1_624 p) ec41470_3772_1_742 (ec41470_3772_1_87 (nat_lit 64) (ec41470_3772_1_595 p) ec41470_3772_1_128 ((ec41470_3772_1_521 p).1 (ec41470_3772_1_2103 p)))

private theorem ec41470_3772_1_2110 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec41470_3772_1_253 (ec41470_3772_1_1296 p)) (Nat.add ec41470_3772_1_995 ec41470_3772_1_992) Bool.true → @LT.lt Real Real.instLT ec41470_3772_1_742 (ec41470_3772_1_624 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec41470_3772_1_253 (ec41470_3772_1_1296 p) (Nat.add ec41470_3772_1_995 ec41470_3772_1_992) ec41470_3772_1_742 (ec41470_3772_1_624 p) (Nat.add ec41470_3772_1_441 ec41470_3772_1_529) (ec41470_3772_1_326 ec41470_3772_1_165) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_3772_1_1367 p) ec41470_3772_1_228 ec41470_3772_1_613 ec41470_3772_1_441 ec41470_3772_1_529 (ec41470_3772_1_1363 p ec41470_3772_1_54 ec41470_3772_1_228 ec41470_3772_1_328 (ec41470_3772_1_1874 p)) (ec41470_3772_1_1378 p ec41470_3772_1_587 ec41470_3772_1_494 (nat_lit 64) (ec41470_3772_1_1363 p ec41470_3772_1_85 ec41470_3772_1_587 ec41470_3772_1_628 (ec41470_3772_1_1804 p)))) (ec41470_3772_1_1364 p ec41470_3772_1_165 (ec41470_3772_1_624 p) ec41470_3772_1_987 (ec41470_3772_1_1366 p)) (nat_lit 639) ((by decide +kernel))

private theorem ec41470_3772_1_2119 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 121694457621724331548137836746446726453840) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 121694457621724331548137836746446726453840) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 121694457621724331548137836746446726453840) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)

private theorem ec41470_3772_1_2120 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)

private theorem ec41470_3772_1_2121 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 121694457621724331548137836746446726453840) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 121694457621724331548137836746446726453840) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 121694457621724331548137836746446726453840) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)

private theorem ec41470_3772_1_2122 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 121694457621724331548137836746446726453840) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 121694457621724331548137836746446726453840) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 121694457621724331548137836746446726453840) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)

private theorem ec41470_3772_1_2124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3772_1_2123 p r)

private theorem ec41470_3772_1_2125 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_3772_1_2123 p r)

private theorem ec41470_3772_1_2126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3772_1_2123 p r)

private theorem ec41470_3772_1_2127 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3772_1_2123 p r)

private theorem ec41470_3772_1_2128 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3772_1_2123 p r)

private theorem ec41470_3772_1_2129 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3772_1_2123 p r)

private theorem ec41470_3772_1_2130 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_3772_1_2123 p r)

private theorem ec41470_3772_1_2131 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec41470_3772_1_2123 p r)

private theorem ec41470_3772_1_2132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_3772_1_2123 p r)

private theorem ec41470_3772_1_2133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3772_1_2123 p r)

private theorem ec41470_3772_1_2134 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3772_1_2123 p r)

private theorem ec41470_3772_1_2135 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) ec41470_3772_1_128 ec41470_3772_1_1175 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3772_1_128) (Nat.mul n ec41470_3772_1_1175) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2129 p r ec41470_3772_1_128 ec41470_3772_1_1175

private theorem ec41470_3772_1_2136 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_587) ec41470_3772_1_1205 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3772_1_587)) (Nat.mul n ec41470_3772_1_1205) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2126 p r ec41470_3772_1_587 ec41470_3772_1_1205

private theorem ec41470_3772_1_2137 :
    @LT.lt Real Real.instLT ec41470_3772_1_210 ec41470_3772_1_139 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956 (Nat.add ec41470_3772_1_640 ec41470_3772_1_684) ec41470_3772_1_210 ec41470_3772_1_139 (Nat.mul (nat_lit 69) ec41470_3772_1_286) (Nat.mul (nat_lit 100) ec41470_3772_1_471) (ec41470_3772_1_1066 ec41470_3772_1_128 ec41470_3772_1_286 (nat_lit 69) (ec41470_3772_1_1053 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec41470_3772_1_1778)) (ec41470_3772_1_1065 ec41470_3772_1_73 ec41470_3772_1_471 (nat_lit 100) (ec41470_3772_1_1061 ec41470_3772_1_116 ec41470_3772_1_73 ec41470_3772_1_806 ec41470_3772_1_1058)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3772_1_1054 ec41470_3772_1_640 ec41470_3772_1_684 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3772_1_1054 ec41470_3772_1_210 ec41470_3772_1_606 ec41470_3772_1_371 ec41470_3772_1_442 (ec41470_3772_1_1065 ec41470_3772_1_128 ec41470_3772_1_277 (nat_lit 69) (ec41470_3772_1_1061 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec41470_3772_1_1778)) (ec41470_3772_1_1066 ec41470_3772_1_587 ec41470_3772_1_347 (nat_lit 100) (ec41470_3772_1_1053 ec41470_3772_1_42 ec41470_3772_1_587 ec41470_3772_1_404 ec41470_3772_1_1604)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3772_1_1054 ec41470_3772_1_647 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3772_1_1054 ec41470_3772_1_587 ec41470_3772_1_73 ec41470_3772_1_352 ec41470_3772_1_438 (ec41470_3772_1_1061 ec41470_3772_1_42 ec41470_3772_1_587 ec41470_3772_1_404 ec41470_3772_1_1604) (ec41470_3772_1_1053 ec41470_3772_1_116 ec41470_3772_1_73 ec41470_3772_1_806 ec41470_3772_1_1058) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))

private theorem ec41470_3772_1_2139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1235 p) (Nat.mul (Nat.succ (nat_lit 255)) ec41470_3772_1_648) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3772_1_1235 p) ec41470_3772_1_648 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3772_1_1235 p) ec41470_3772_1_817 (ec41470_3772_1_180 p) ec41470_3772_1_445 ec41470_3772_1_384 (ec41470_3772_1_1250 p ec41470_3772_1_109 ec41470_3772_1_817 (ec41470_3772_1_600 p) (ec41470_3772_1_1245 p)) (ec41470_3772_1_1251 p ec41470_3772_1_12 (ec41470_3772_1_180 p) ec41470_3772_1_332 (ec41470_3772_1_1746 p)) (ec41470_3772_1_2102 p))

private theorem ec41470_3772_1_2141 :
    @LT.lt Real Real.instLT ec41470_3772_1_231 ec41470_3772_1_127 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951 (Nat.add ec41470_3772_1_685 ec41470_3772_1_739) ec41470_3772_1_231 ec41470_3772_1_127 (Nat.mul (nat_lit 20493) ec41470_3772_1_291) (Nat.mul (nat_lit 12800) ec41470_3772_1_458) (ec41470_3772_1_1069 ec41470_3772_1_128 ec41470_3772_1_291 (nat_lit 20493) (ec41470_3772_1_1056 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec41470_3772_1_1777)) (ec41470_3772_1_1067 ec41470_3772_1_69 ec41470_3772_1_458 (nat_lit 12800) (ec41470_3772_1_1060 ec41470_3772_1_94 ec41470_3772_1_69 ec41470_3772_1_809 ec41470_3772_1_1059)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3772_1_1050 ec41470_3772_1_685 ec41470_3772_1_739 Bool.true Bool.false (ec41470_3772_1_1068 ec41470_3772_1_650 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3772_1_1050 ec41470_3772_1_210 ec41470_3772_1_606 ec41470_3772_1_389 ec41470_3772_1_429 (ec41470_3772_1_1067 ec41470_3772_1_128 ec41470_3772_1_279 (nat_lit 69) (ec41470_3772_1_1060 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec41470_3772_1_1777)) (ec41470_3772_1_1069 ec41470_3772_1_587 ec41470_3772_1_386 (nat_lit 100) (ec41470_3772_1_1056 ec41470_3772_1_24 ec41470_3772_1_587 ec41470_3772_1_357 ec41470_3772_1_1603)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec41470_3772_1_1068 ec41470_3772_1_694 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec41470_3772_1_1050 ec41470_3772_1_615 ec41470_3772_1_129 ec41470_3772_1_466 ec41470_3772_1_515 (ec41470_3772_1_1067 ec41470_3772_1_587 ec41470_3772_1_348 (nat_lit 594) (ec41470_3772_1_1060 ec41470_3772_1_24 ec41470_3772_1_587 ec41470_3772_1_357 ec41470_3772_1_1603)) (ec41470_3772_1_1069 ec41470_3772_1_69 ec41470_3772_1_439 (nat_lit 256) (ec41470_3772_1_1056 ec41470_3772_1_94 ec41470_3772_1_69 ec41470_3772_1_809 ec41470_3772_1_1059)) ec41470_3772_1_421)))

private theorem ec41470_3772_1_2147 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_879 p).1 ((ec41470_3772_1_483 p).1 (ec41470_3772_1_2106 p)) ((ec41470_3772_1_482 p).1 (ec41470_3772_1_2106 p))

private theorem ec41470_3772_1_2148 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_580 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_579 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_879 p).2.2.2.2.2.2.2.2.2.2.1 (ec41470_3772_1_2147 p)

private theorem ec41470_3772_1_2151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1367 p) ec41470_3772_1_992 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1367 p) (Nat.add ec41470_3772_1_995 ec41470_3772_1_992) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1375 p ec41470_3772_1_995 ec41470_3772_1_992 Bool.true Bool.true (ec41470_3772_1_1375 p ec41470_3772_1_548 ec41470_3772_1_777 Bool.false Bool.true (ec41470_3772_1_1371 p ec41470_3772_1_506 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3772_1_1367 p) ec41470_3772_1_228 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_464 (nat_lit 0) (ec41470_3772_1_1364 p ec41470_3772_1_54 ec41470_3772_1_228 ec41470_3772_1_328 (ec41470_3772_1_1874 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_3772_1_1367 p)) ec41470_3772_1_420)) (ec41470_3772_1_1371 p ec41470_3772_1_730 Bool.true (nat_lit 4095) (ec41470_3772_1_1376 p ec41470_3772_1_614 ec41470_3772_1_223 ec41470_3772_1_527 ec41470_3772_1_435 (ec41470_3772_1_1368 p ec41470_3772_1_587 ec41470_3772_1_513 (nat_lit 10) (ec41470_3772_1_1364 p ec41470_3772_1_85 ec41470_3772_1_587 ec41470_3772_1_628 (ec41470_3772_1_1804 p))) (ec41470_3772_1_1378 p ec41470_3772_1_128 ec41470_3772_1_327 (nat_lit 7) (ec41470_3772_1_1944 p)) ec41470_3772_1_2052)))

private theorem ec41470_3772_1_2154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_1027 (ec41470_3772_1_2068 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_1027 (ec41470_3772_1_626 p) (ec41470_3772_1_2068 p r) (ec41470_3772_1_2078 p r)

private theorem ec41470_3772_1_2157 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3772_1_838 p r).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_888 p) (ec41470_3772_1_8 p r) (ec41470_3772_1_2096 p) (ec41470_3772_1_111 p r)) ((ec41470_3772_1_767 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 68) ec41470_3772_1_80 (ec41470_3772_1_937 p) ec41470_3772_1_740 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_734 p) (nat_lit 0) ec41470_3772_1_302 (ec41470_3772_1_1016 p) (ec41470_3772_1_1563 p) (nat_lit 0) ((by decide +kernel)) (ec41470_3772_1_1295 p Bool.true Bool.false (ec41470_3772_1_1122 p Bool.true (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3772_1_1008 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_117 p) (nat_lit 0) ec41470_3772_1_167 (ec41470_3772_1_1019 p) (ec41470_3772_1_1729 p) (ec41470_3772_1_2103 p))) (ec41470_3772_1_1934 p))))

private theorem ec41470_3772_1_2158 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_8 p r) (ec41470_3772_1_778 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_8 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_778 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3772_1_860 p r).2.2.2.2.2.2.1 (ec41470_3772_1_2157 p r)

private theorem ec41470_3772_1_2166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_1462 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 32) ec41470_3772_1_95 (ec41470_3772_1_1739 p) (Nat.add ec41470_3772_1_400 ec41470_3772_1_555) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_1462 p) (nat_lit 0) (ec41470_3772_1_138 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_3772_1_1751 p)) (ec41470_3772_1_1750 p (nat_lit 1) (ec41470_3772_1_1462 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec41470_3772_1_1946 p)) (nat_lit 6) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3772_1_1751 p) ec41470_3772_1_400 ec41470_3772_1_555 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3772_1_1751 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_1320 p) (nat_lit 0) ec41470_3772_1_245 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3772_1_1751 p)) (ec41470_3772_1_1755 p ec41470_3772_1_31 (ec41470_3772_1_1320 p) (ec41470_3772_1_1482 p) (ec41470_3772_1_1752 p)) (ec41470_3772_1_1323 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3772_1_1751 p) (ec41470_3772_1_1320 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec41470_3772_1_1462 p)) ec41470_3772_1_312 ec41470_3772_1_261 (ec41470_3772_1_1750 p ec41470_3772_1_31 (ec41470_3772_1_1320 p) (ec41470_3772_1_1482 p) (ec41470_3772_1_1752 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3772_1_1751 p) (ec41470_3772_1_1462 p) ec41470_3772_1_160 (nat_lit 7) (ec41470_3772_1_1755 p (nat_lit 1) (ec41470_3772_1_1462 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec41470_3772_1_1946 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3772_1_1462 p) (ec41470_3772_1_1320 p) Bool.false (nat_lit 1) (nat_lit 6) (ec41470_3772_1_1536 p))))

private theorem ec41470_3772_1_2171 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_1151 (ec41470_3772_1_2116 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_1151 (ec41470_3772_1_626 p) (ec41470_3772_1_2116 p r) (ec41470_3772_1_2120 p r)

private theorem ec41470_3772_1_2173 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_994 (ec41470_3772_1_2063 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_994 (ec41470_3772_1_624 p) (ec41470_3772_1_2063 p r) (ec41470_3772_1_2154 p r)

private theorem ec41470_3772_1_2183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_983 (ec41470_3772_1_2060 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_983 (ec41470_3772_1_320 p) (ec41470_3772_1_2060 p r) (ec41470_3772_1_2173 p r)

private theorem ec41470_3772_1_2187 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1030 (Nat.add ec41470_3772_1_802 ec41470_3772_1_1303) (Bool.or Bool.true Bool.true) :=
  ec41470_3772_1_1044 ec41470_3772_1_802 ec41470_3772_1_1303 Bool.true Bool.true (ec41470_3772_1_1038 ec41470_3772_1_759 Bool.true (nat_lit 12799) (ec41470_3772_1_1045 ec41470_3772_1_210 ec41470_3772_1_139 ec41470_3772_1_444 ec41470_3772_1_571 (ec41470_3772_1_1210 (nat_lit 69) ec41470_3772_1_1852) (ec41470_3772_1_1040 ec41470_3772_1_73 ec41470_3772_1_541 (nat_lit 100) (ec41470_3772_1_1032 ec41470_3772_1_184 ec41470_3772_1_73 ec41470_3772_1_727 ec41470_3772_1_1029)) ec41470_3772_1_2137)) (ec41470_3772_1_1044 ec41470_3772_1_772 ec41470_3772_1_988 Bool.true Bool.false (ec41470_3772_1_1038 ec41470_3772_1_719 Bool.true (nat_lit 99) (ec41470_3772_1_1045 ec41470_3772_1_231 ec41470_3772_1_132 ec41470_3772_1_437 ec41470_3772_1_530 (ec41470_3772_1_1210 (nat_lit 20493) ec41470_3772_1_1852) (ec41470_3772_1_1040 ec41470_3772_1_62 ec41470_3772_1_502 (nat_lit 1280) (ec41470_3772_1_1032 ec41470_3772_1_99 ec41470_3772_1_62 ec41470_3772_1_577 ec41470_3772_1_1575)) (ec41470_3772_1_274 ec41470_3772_1_728 (Nat.add ec41470_3772_1_707 ec41470_3772_1_709) ec41470_3772_1_231 ec41470_3772_1_132 ec41470_3772_1_402 (Nat.mul (nat_lit 1280) ec41470_3772_1_406) (ec41470_3772_1_855 ec41470_3772_1_128 ec41470_3772_1_305 (nat_lit 20493) (ec41470_3772_1_842 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec41470_3772_1_1629)) (ec41470_3772_1_873 ec41470_3772_1_62 ec41470_3772_1_406 (nat_lit 1280) (ec41470_3772_1_849 ec41470_3772_1_51 ec41470_3772_1_62 ec41470_3772_1_336 ec41470_3772_1_1424)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3772_1_841 ec41470_3772_1_707 ec41470_3772_1_709 Bool.true Bool.false (ec41470_3772_1_854 ec41470_3772_1_664 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3772_1_841 ec41470_3772_1_231 ec41470_3772_1_127 ec41470_3772_1_373 ec41470_3772_1_512 (ec41470_3772_1_873 ec41470_3772_1_128 ec41470_3772_1_242 (nat_lit 20493) (ec41470_3772_1_849 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec41470_3772_1_1629)) (ec41470_3772_1_855 ec41470_3772_1_69 ec41470_3772_1_472 (nat_lit 12800) (ec41470_3772_1_842 ec41470_3772_1_114 ec41470_3772_1_69 ec41470_3772_1_582 ec41470_3772_1_846)) ec41470_3772_1_2141)) (ec41470_3772_1_854 ec41470_3772_1_677 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3772_1_841 ec41470_3772_1_134 ec41470_3772_1_62 ec41470_3772_1_499 ec41470_3772_1_376 (ec41470_3772_1_873 ec41470_3772_1_69 ec41470_3772_1_459 (nat_lit 10) (ec41470_3772_1_849 ec41470_3772_1_114 ec41470_3772_1_69 ec41470_3772_1_582 ec41470_3772_1_846)) (ec41470_3772_1_842 ec41470_3772_1_51 ec41470_3772_1_62 ec41470_3772_1_336 ec41470_3772_1_1424) ec41470_3772_1_218)))))) (ec41470_3772_1_1038 ec41470_3772_1_966 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3772_1_1030 ec41470_3772_1_390 ec41470_3772_1_71 ec41470_3772_1_791 ec41470_3772_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec41470_3772_1_1030 ec41470_3772_1_135 ec41470_3772_1_62 ec41470_3772_1_566 ec41470_3772_1_492 (ec41470_3772_1_1036 ec41470_3772_1_73 ec41470_3772_1_528 (nat_lit 10) (ec41470_3772_1_1025 ec41470_3772_1_184 ec41470_3772_1_73 ec41470_3772_1_727 ec41470_3772_1_1029)) (ec41470_3772_1_1025 ec41470_3772_1_99 ec41470_3772_1_62 ec41470_3772_1_577 ec41470_3772_1_1575)) (ec41470_3772_1_1032 ec41470_3772_1_7 ec41470_3772_1_71 ec41470_3772_1_338 ec41470_3772_1_1763) ec41470_3772_1_416)))

private theorem ec41470_3772_1_2191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_731 p) ec41470_3772_1_1581 → @LT.lt Real Real.instLT (ec41470_3772_1_655 p) (ec41470_3772_1_731 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1448 ec41470_3772_1_1581) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2086 p r (ec41470_3772_1_655 p) (ec41470_3772_1_731 p) ec41470_3772_1_1448 ec41470_3772_1_1581 (ec41470_3772_1_2089 p r (ec41470_3772_1_624 p) ec41470_3772_1_1441 (nat_lit 65536) (ec41470_3772_1_2075 p r ec41470_3772_1_994 (ec41470_3772_1_624 p) (ec41470_3772_1_2063 p r) (ec41470_3772_1_2154 p r)))

private theorem ec41470_3772_1_2213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_624 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_1134) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_1134 (ec41470_3772_1_624 p) (ec41470_3772_1_2114 p r) (ec41470_3772_1_2171 p r)

private theorem ec41470_3772_1_2214 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_1134 (ec41470_3772_1_2114 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_1134 (ec41470_3772_1_624 p) (ec41470_3772_1_2114 p r) (ec41470_3772_1_2171 p r)

private theorem ec41470_3772_1_2215 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_1134) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_1134 (ec41470_3772_1_624 p) (ec41470_3772_1_2114 p r) (ec41470_3772_1_2171 p r)

private theorem ec41470_3772_1_2221 :
    @LT.lt Real Real.instLT ec41470_3772_1_220 ec41470_3772_1_137 :=
  ec41470_3772_1_354 ec41470_3772_1_901 (Nat.add ec41470_3772_1_802 ec41470_3772_1_1303) ec41470_3772_1_220 ec41470_3772_1_137 ec41470_3772_1_467 ec41470_3772_1_503 (ec41470_3772_1_1040 ec41470_3772_1_128 ec41470_3772_1_395 (nat_lit 5865) (ec41470_3772_1_1032 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec41470_3772_1_1817)) (ec41470_3772_1_1036 ec41470_3772_1_71 ec41470_3772_1_431 (nat_lit 256) (ec41470_3772_1_1025 ec41470_3772_1_7 ec41470_3772_1_71 ec41470_3772_1_338 ec41470_3772_1_1763)) (nat_lit 499) ((by decide +kernel)) ec41470_3772_1_2187

private theorem ec41470_3772_1_2228 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (ec41470_3772_1_726 p) ec41470_3772_1_1659 → @LT.lt Real Real.instLT (ec41470_3772_1_659 p) (ec41470_3772_1_726 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1528 ec41470_3772_1_1659) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2124 p r (ec41470_3772_1_659 p) (ec41470_3772_1_726 p) ec41470_3772_1_1528 ec41470_3772_1_1659 (ec41470_3772_1_2126 p r (ec41470_3772_1_626 p) ec41470_3772_1_1523 (nat_lit 65536) (ec41470_3772_1_2119 p r ec41470_3772_1_1151 (ec41470_3772_1_626 p) (ec41470_3772_1_2116 p r) (ec41470_3772_1_2120 p r)))

private theorem ec41470_3772_1_2237 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1218 (Nat.add ec41470_3772_1_350 ec41470_3772_1_496) Bool.true :=
  ec41470_3772_1_2010 ec41470_3772_1_2221

private theorem ec41470_3772_1_2242 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1218 ec41470_3772_1_689 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1218 (Nat.add ec41470_3772_1_668 ec41470_3772_1_689) (Bool.or Bool.true Bool.false) :=
  ec41470_3772_1_1515 ec41470_3772_1_2237

private theorem ec41470_3772_1_2243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (ec41470_3772_1_716 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_970) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_970 (ec41470_3772_1_716 p) (ec41470_3772_1_2051 p r) (ec41470_3772_1_2183 p r)

private theorem ec41470_3772_1_2244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_716 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_970) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_970 (ec41470_3772_1_716 p) (ec41470_3772_1_2051 p r) (ec41470_3772_1_2183 p r)

private theorem ec41470_3772_1_2245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_970 (ec41470_3772_1_2051 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_970 (ec41470_3772_1_716 p) (ec41470_3772_1_2051 p r) (ec41470_3772_1_2183 p r)

private theorem ec41470_3772_1_2260 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1218 (Nat.add ec41470_3772_1_668 ec41470_3772_1_689) (Bool.or Bool.true Bool.false) :=
  ec41470_3772_1_2242 ec41470_3772_1_1996

private theorem ec41470_3772_1_2264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3772_1_624 p))) (Nat.mul (nat_lit 65536) ec41470_3772_1_1510) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2126 p r (ec41470_3772_1_624 p) ec41470_3772_1_1510 (nat_lit 65536) (ec41470_3772_1_2213 p r)

private theorem ec41470_3772_1_2271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_320 p)) ec41470_3772_1_1429 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_716 p) (ec41470_3772_1_320 p))) (Nat.add ec41470_3772_1_1418 ec41470_3772_1_1429) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2083 p r (ec41470_3772_1_716 p) (ec41470_3772_1_320 p) ec41470_3772_1_1418 ec41470_3772_1_1429 (ec41470_3772_1_2244 p r)

private theorem ec41470_3772_1_2277 :
    @LT.lt Real Real.instLT ec41470_3772_1_220 ec41470_3772_1_844 :=
  ec41470_3772_1_2061 ec41470_3772_1_2260

private theorem ec41470_3772_1_2287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_917 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_943) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_943 (ec41470_3772_1_917 p) (ec41470_3772_1_2029 p r) (ec41470_3772_1_2245 p r)

private theorem ec41470_3772_1_2288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (ec41470_3772_1_917 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_943) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_943 (ec41470_3772_1_917 p) (ec41470_3772_1_2029 p r) (ec41470_3772_1_2245 p r)

private theorem ec41470_3772_1_2289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_943 (ec41470_3772_1_2029 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_943 (ec41470_3772_1_917 p) (ec41470_3772_1_2029 p r) (ec41470_3772_1_2245 p r)

private theorem ec41470_3772_1_2296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_1111 (ec41470_3772_1_2113 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_1111 ec41470_3772_1_63 (ec41470_3772_1_2113 p r) (ec41470_3772_1_2214 p r)

private theorem ec41470_3772_1_2297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) ec41470_3772_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_1111) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_1111 ec41470_3772_1_63 (ec41470_3772_1_2113 p r) (ec41470_3772_1_2214 p r)

private theorem ec41470_3772_1_2298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_1111) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_1111 ec41470_3772_1_63 (ec41470_3772_1_2113 p r) (ec41470_3772_1_2214 p r)

private theorem ec41470_3772_1_2300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1235 p) (Nat.add ec41470_3772_1_350 ec41470_3772_1_496) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2031 p ec41470_3772_1_2277

private theorem ec41470_3772_1_2302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1235 p) ec41470_3772_1_689 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1235 p) (Nat.add ec41470_3772_1_668 ec41470_3772_1_689) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1527 p (ec41470_3772_1_2300 p)

private theorem ec41470_3772_1_2316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (ec41470_3772_1_731 p) ec41470_3772_1_1649 → @LT.lt Real Real.instLT (ec41470_3772_1_655 p) (ec41470_3772_1_731 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1521 ec41470_3772_1_1649) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2124 p r (ec41470_3772_1_655 p) (ec41470_3772_1_731 p) ec41470_3772_1_1521 ec41470_3772_1_1649 (ec41470_3772_1_2264 p r)

private theorem ec41470_3772_1_2326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_84 p r) ec41470_3772_1_1222 → @LE.le Real Real.instLE (ec41470_3772_1_917 p) (ec41470_3772_1_84 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1409 ec41470_3772_1_1222) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2082 p r (ec41470_3772_1_917 p) (ec41470_3772_1_84 p r) ec41470_3772_1_1409 ec41470_3772_1_1222 (ec41470_3772_1_2287 p r)

private theorem ec41470_3772_1_2341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (ec41470_3772_1_180 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_926) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_926 (ec41470_3772_1_180 p) (ec41470_3772_1_2011 p r) (ec41470_3772_1_2289 p r)

private theorem ec41470_3772_1_2342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_926 (ec41470_3772_1_2011 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_926 (ec41470_3772_1_180 p) (ec41470_3772_1_2011 p r) (ec41470_3772_1_2289 p r)

private theorem ec41470_3772_1_2343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_180 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_926) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_926 (ec41470_3772_1_180 p) (ec41470_3772_1_2011 p r) (ec41470_3772_1_2289 p r)

private theorem ec41470_3772_1_2350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_63)) ec41470_3772_1_1502 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2131 p r ec41470_3772_1_63 ec41470_3772_1_1502 (ec41470_3772_1_2297 p r)

private theorem ec41470_3772_1_2351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3772_1_63)) (Nat.mul (nat_lit 256) ec41470_3772_1_1504) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2126 p r ec41470_3772_1_63 ec41470_3772_1_1504 (nat_lit 256) (ec41470_3772_1_2298 p r)

private theorem ec41470_3772_1_2361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1235 p) (Nat.add ec41470_3772_1_668 ec41470_3772_1_689) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2302 p (ec41470_3772_1_2139 p)

private theorem ec41470_3772_1_2381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec41470_3772_1_180 p))) (Nat.mul (nat_lit 300) ec41470_3772_1_1397) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2089 p r (ec41470_3772_1_180 p) ec41470_3772_1_1397 (nat_lit 300) (ec41470_3772_1_2343 p r)

private theorem ec41470_3772_1_2386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3772_1_220 (ec41470_3772_1_315 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2054 p (ec41470_3772_1_2361 p)

private theorem ec41470_3772_1_2389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) ec41470_3772_1_77 ec41470_3772_1_1307 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_180 p) ec41470_3772_1_77) (Nat.add ec41470_3772_1_1398 ec41470_3772_1_1307) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2085 p r (ec41470_3772_1_180 p) ec41470_3772_1_77 ec41470_3772_1_1398 ec41470_3772_1_1307 (ec41470_3772_1_2341 p r)

private theorem ec41470_3772_1_2402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_1306 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_1084) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_1084 (ec41470_3772_1_1306 p r) (ec41470_3772_1_2109 p r) (ec41470_3772_1_2296 p r)

private theorem ec41470_3772_1_2403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_1306 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_1084) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_1084 (ec41470_3772_1_1306 p r) (ec41470_3772_1_2109 p r) (ec41470_3772_1_2296 p r)

private theorem ec41470_3772_1_2404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_1084 (ec41470_3772_1_2109 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_1084 (ec41470_3772_1_1306 p r) (ec41470_3772_1_2109 p r) (ec41470_3772_1_2296 p r)

private theorem ec41470_3772_1_2408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_884 (ec41470_3772_1_2001 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_884 (ec41470_3772_1_67 p) (ec41470_3772_1_2001 p r) (ec41470_3772_1_2342 p r)

private theorem ec41470_3772_1_2409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_67 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_884) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_884 (ec41470_3772_1_67 p) (ec41470_3772_1_2001 p r) (ec41470_3772_1_2342 p r)

private theorem ec41470_3772_1_2410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (ec41470_3772_1_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_884) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_884 (ec41470_3772_1_67 p) (ec41470_3772_1_2001 p r) (ec41470_3772_1_2342 p r)

private theorem ec41470_3772_1_2412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1118 p) (Nat.add ec41470_3772_1_374 ec41470_3772_1_460) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1999 p (ec41470_3772_1_2386 p)

private theorem ec41470_3772_1_2413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1118 p) (Nat.mul (Nat.succ (nat_lit 299)) ec41470_3772_1_637) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1341 p (ec41470_3772_1_2412 p)

private theorem ec41470_3772_1_2421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1118 p) ec41470_3772_1_713 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1118 p) (Nat.add ec41470_3772_1_682 ec41470_3772_1_713) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1489 p (ec41470_3772_1_2413 p)

private theorem ec41470_3772_1_2429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) ec41470_3772_1_604 ec41470_3772_1_1229 → @LE.le Real Real.instLE ec41470_3772_1_126 ec41470_3772_1_604 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1512 ec41470_3772_1_1229) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2128 p r ec41470_3772_1_126 ec41470_3772_1_604 ec41470_3772_1_1512 ec41470_3772_1_1229 (ec41470_3772_1_2351 p r)

private theorem ec41470_3772_1_2433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) ec41470_3772_1_72 ec41470_3772_1_1485 → @Eq Real ec41470_3772_1_72 ec41470_3772_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1502 ec41470_3772_1_1485) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2134 p r ec41470_3772_1_96 ec41470_3772_1_72 ec41470_3772_1_1502 ec41470_3772_1_1485 (ec41470_3772_1_2350 p r)

private theorem ec41470_3772_1_2438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_624 p) ec41470_3772_1_1440 → @Eq Real (ec41470_3772_1_624 p) (ec41470_3772_1_275 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1411 ec41470_3772_1_1440) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2081 p r (ec41470_3772_1_275 p) (ec41470_3772_1_624 p) ec41470_3772_1_1411 ec41470_3772_1_1440 (ec41470_3772_1_2381 p r)

private theorem ec41470_3772_1_2441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1118 p) (Nat.add ec41470_3772_1_682 ec41470_3772_1_713) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2421 p (ec41470_3772_1_1977 p)

private theorem ec41470_3772_1_2453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_68) ec41470_3772_1_1152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_67 p) ec41470_3772_1_68)) (Nat.add ec41470_3772_1_1396 ec41470_3772_1_1152) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2083 p r (ec41470_3772_1_67 p) ec41470_3772_1_68 ec41470_3772_1_1396 ec41470_3772_1_1152 (ec41470_3772_1_2409 p r)

private theorem ec41470_3772_1_2465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3772_1_217 (ec41470_3772_1_660 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2000 p (ec41470_3772_1_2441 p)

private theorem ec41470_3772_1_2476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_78 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_856) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_856 (ec41470_3772_1_78 p) (ec41470_3772_1_1994 p r) (ec41470_3772_1_2408 p r)

private theorem ec41470_3772_1_2477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_856 (ec41470_3772_1_1994 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_856 (ec41470_3772_1_78 p) (ec41470_3772_1_1994 p r) (ec41470_3772_1_2408 p r)

private theorem ec41470_3772_1_2478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (ec41470_3772_1_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_856) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_856 (ec41470_3772_1_78 p) (ec41470_3772_1_1994 p r) (ec41470_3772_1_2408 p r)

private theorem ec41470_3772_1_2479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_898 p r)) ec41470_3772_1_1273 → @Eq Real (ec41470_3772_1_1306 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_898 p r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1497 ec41470_3772_1_1273) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2132 p r (ec41470_3772_1_1306 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_898 p r)) ec41470_3772_1_1497 ec41470_3772_1_1273 (ec41470_3772_1_2402 p r)

private theorem ec41470_3772_1_2491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1367 p) (Nat.add ec41470_3772_1_425 ec41470_3772_1_557) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2070 p (ec41470_3772_1_2465 p)

private theorem ec41470_3772_1_2495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1367 p) (Nat.mul (Nat.succ (nat_lit 9)) ec41470_3772_1_763) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1514 p (ec41470_3772_1_2491 p)

private theorem ec41470_3772_1_2498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1367 p) ec41470_3772_1_524 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1367 p) (Nat.add ec41470_3772_1_798 ec41470_3772_1_524) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1570 p (ec41470_3772_1_2495 p)

private theorem ec41470_3772_1_2502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_1062 (ec41470_3772_1_2104 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_1062 (ec41470_3772_1_1334 p r) (ec41470_3772_1_2104 p r) (ec41470_3772_1_2404 p r)

private theorem ec41470_3772_1_2503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_1334 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_1062) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_1062 (ec41470_3772_1_1334 p r) (ec41470_3772_1_2104 p r) (ec41470_3772_1_2404 p r)

private theorem ec41470_3772_1_2504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_1334 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_1062) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_1062 (ec41470_3772_1_1334 p r) (ec41470_3772_1_2104 p r) (ec41470_3772_1_2404 p r)

private theorem ec41470_3772_1_2505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec41470_3772_1_78 p))) (Nat.mul (nat_lit 1000) ec41470_3772_1_1382) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2089 p r (ec41470_3772_1_78 p) ec41470_3772_1_1382 (nat_lit 1000) (ec41470_3772_1_2476 p r)

private theorem ec41470_3772_1_2506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_716 p) (ec41470_3772_1_320 p))) (Nat.add ec41470_3772_1_1418 ec41470_3772_1_1429) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2271 p r (ec41470_3772_1_2075 p r ec41470_3772_1_983 (ec41470_3772_1_320 p) (ec41470_3772_1_2060 p r) (ec41470_3772_1_2173 p r))

private theorem ec41470_3772_1_2516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1367 p) (Nat.add ec41470_3772_1_798 ec41470_3772_1_524) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2498 p (ec41470_3772_1_2028 p)

private theorem ec41470_3772_1_2517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_839 (ec41470_3772_1_1981 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_839 (ec41470_3772_1_583 p) (ec41470_3772_1_1981 p r) (ec41470_3772_1_2477 p r)

private theorem ec41470_3772_1_2518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_583 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_839) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_839 (ec41470_3772_1_583 p) (ec41470_3772_1_1981 p r) (ec41470_3772_1_2477 p r)

private theorem ec41470_3772_1_2519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (ec41470_3772_1_583 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_839) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_839 (ec41470_3772_1_583 p) (ec41470_3772_1_1981 p r) (ec41470_3772_1_2477 p r)

private theorem ec41470_3772_1_2525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_583 p) ec41470_3772_1_1379 → @Eq Real (ec41470_3772_1_583 p) (ec41470_3772_1_147 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1391 ec41470_3772_1_1379) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2081 p r (ec41470_3772_1_147 p) (ec41470_3772_1_583 p) ec41470_3772_1_1391 ec41470_3772_1_1379 (ec41470_3772_1_2505 p r)

private theorem ec41470_3772_1_2534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_917 p) ec41470_3772_1_1406 → @Eq Real (ec41470_3772_1_917 p) (ec41470_3772_1_861 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1742 ec41470_3772_1_1406) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2081 p r (ec41470_3772_1_861 p) (ec41470_3772_1_917 p) ec41470_3772_1_1742 ec41470_3772_1_1406 (ec41470_3772_1_2506 p r)

private theorem ec41470_3772_1_2539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_67 p) ec41470_3772_1_1393 → @Eq Real (ec41470_3772_1_67 p) (ec41470_3772_1_583 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1373 ec41470_3772_1_1393) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2081 p r (ec41470_3772_1_583 p) (ec41470_3772_1_67 p) ec41470_3772_1_1373 ec41470_3772_1_1393 (ec41470_3772_1_2518 p r)

private theorem ec41470_3772_1_2541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (ec41470_3772_1_1306 p r) ec41470_3772_1_1498 → @Eq Real (ec41470_3772_1_1334 p r) (ec41470_3772_1_1306 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1490 ec41470_3772_1_1498) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2132 p r (ec41470_3772_1_1334 p r) (ec41470_3772_1_1306 p r) ec41470_3772_1_1490 ec41470_3772_1_1498 (ec41470_3772_1_2503 p r)

private theorem ec41470_3772_1_2548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_593 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_816) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_816 (ec41470_3772_1_593 p) (ec41470_3772_1_1958 p r) (ec41470_3772_1_2517 p r)

private theorem ec41470_3772_1_2549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_816 (ec41470_3772_1_1958 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_816 (ec41470_3772_1_593 p) (ec41470_3772_1_1958 p r) (ec41470_3772_1_2517 p r)

private theorem ec41470_3772_1_2550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (ec41470_3772_1_593 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_816) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_816 (ec41470_3772_1_593 p) (ec41470_3772_1_1958 p r) (ec41470_3772_1_2517 p r)

private theorem ec41470_3772_1_2559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_1024) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_1024 ec41470_3772_1_72 (ec41470_3772_1_2097 p r) (ec41470_3772_1_2502 p r)

private theorem ec41470_3772_1_2560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_1024 (ec41470_3772_1_2097 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_1024 ec41470_3772_1_72 (ec41470_3772_1_2097 p r) (ec41470_3772_1_2502 p r)

private theorem ec41470_3772_1_2561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) ec41470_3772_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_1024) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_1024 ec41470_3772_1_72 (ec41470_3772_1_2097 p r) (ec41470_3772_1_2502 p r)

private theorem ec41470_3772_1_2566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_624 p) (ec41470_3772_1_275 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1411 ec41470_3772_1_1440) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2438 p r (ec41470_3772_1_2074 p r ec41470_3772_1_994 (ec41470_3772_1_624 p) (ec41470_3772_1_2063 p r) (ec41470_3772_1_2154 p r))

private theorem ec41470_3772_1_2568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1411 ec41470_3772_1_1440) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2566 p r (ec41470_3772_1_526 p)

private theorem ec41470_3772_1_2574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) ec41470_3772_1_233 ec41470_3772_1_1115 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_593 p) ec41470_3772_1_233) (Nat.add ec41470_3772_1_1359 ec41470_3772_1_1115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2085 p r (ec41470_3772_1_593 p) ec41470_3772_1_233 ec41470_3772_1_1359 ec41470_3772_1_1115 (ec41470_3772_1_2550 p r)

private theorem ec41470_3772_1_2575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1367 p) (Nat.add ec41470_3772_1_995 ec41470_3772_1_992) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2151 p (ec41470_3772_1_2516 p)

private theorem ec41470_3772_1_2576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_654 p) ec41470_3772_1_1353 → @Eq Real (ec41470_3772_1_654 p) (ec41470_3772_1_593 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1360 ec41470_3772_1_1353) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2081 p r (ec41470_3772_1_593 p) (ec41470_3772_1_654 p) ec41470_3772_1_1360 ec41470_3772_1_1353 (ec41470_3772_1_2548 p r)

private theorem ec41470_3772_1_2584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (ec41470_3772_1_654 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_782) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_782 (ec41470_3772_1_654 p) (ec41470_3772_1_1945 p r) (ec41470_3772_1_2549 p r)

private theorem ec41470_3772_1_2585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_654 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_782) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_782 (ec41470_3772_1_654 p) (ec41470_3772_1_1945 p r) (ec41470_3772_1_2549 p r)

private theorem ec41470_3772_1_2586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_782 (ec41470_3772_1_1945 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_782 (ec41470_3772_1_654 p) (ec41470_3772_1_1945 p r) (ec41470_3772_1_2549 p r)

private theorem ec41470_3772_1_2592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 3473407)) ec41470_3772_1_1741) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1741 Bool.false (nat_lit 3473407) (ec41470_3772_1_2568 p r)

private theorem ec41470_3772_1_2602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3772_1_742 (ec41470_3772_1_624 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2110 p (ec41470_3772_1_2575 p)

private theorem ec41470_3772_1_2606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_78 p) ec41470_3772_1_1385 → @LE.le Real Real.instLE (ec41470_3772_1_654 p) (ec41470_3772_1_78 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1351 ec41470_3772_1_1385) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2082 p r (ec41470_3772_1_654 p) (ec41470_3772_1_78 p) ec41470_3772_1_1351 ec41470_3772_1_1385 (ec41470_3772_1_2585 p r)

private theorem ec41470_3772_1_2614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_595 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_760) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_760 (ec41470_3772_1_595 p) (ec41470_3772_1_1930 p r) (ec41470_3772_1_2586 p r)

private theorem ec41470_3772_1_2615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (ec41470_3772_1_595 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_760) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_760 (ec41470_3772_1_595 p) (ec41470_3772_1_1930 p r) (ec41470_3772_1_2586 p r)

private theorem ec41470_3772_1_2616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_760 (ec41470_3772_1_1930 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_760 (ec41470_3772_1_595 p) (ec41470_3772_1_1930 p r) (ec41470_3772_1_2586 p r)

private theorem ec41470_3772_1_2619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1670 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1745 ec41470_3772_1_1670) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1745 ec41470_3772_1_1670 Bool.false Bool.false (ec41470_3772_1_2592 p r)

private theorem ec41470_3772_1_2621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_320 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_1004) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_1004 (ec41470_3772_1_320 p) (ec41470_3772_1_2091 p r) (ec41470_3772_1_2560 p r)

private theorem ec41470_3772_1_2622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_1004 (ec41470_3772_1_2091 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_1004 (ec41470_3772_1_320 p) (ec41470_3772_1_2091 p r) (ec41470_3772_1_2560 p r)

private theorem ec41470_3772_1_2623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_320 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_1004) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_1004 (ec41470_3772_1_320 p) (ec41470_3772_1_2091 p r) (ec41470_3772_1_2560 p r)

private theorem ec41470_3772_1_2627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec41470_3772_1_595 p) ec41470_3772_1_214 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2108 p (ec41470_3772_1_2602 p)

private theorem ec41470_3772_1_2628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3772_1_214 (ec41470_3772_1_595 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_717 p (ec41470_3772_1_2627 p)

private theorem ec41470_3772_1_2643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) ec41470_3772_1_233 ec41470_3772_1_1115 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_595 p) ec41470_3772_1_233) (Nat.add ec41470_3772_1_1347 ec41470_3772_1_1115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2085 p r (ec41470_3772_1_595 p) ec41470_3772_1_233 ec41470_3772_1_1347 ec41470_3772_1_1115 (ec41470_3772_1_2615 p r)

private theorem ec41470_3772_1_2644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_652 p) ec41470_3772_1_1327 → @Eq Real (ec41470_3772_1_652 p) (ec41470_3772_1_595 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1340 ec41470_3772_1_1327) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2081 p r (ec41470_3772_1_595 p) (ec41470_3772_1_652 p) ec41470_3772_1_1340 ec41470_3772_1_1327 (ec41470_3772_1_2614 p r)

private theorem ec41470_3772_1_2645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (ec41470_3772_1_652 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_732) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_732 (ec41470_3772_1_652 p) (ec41470_3772_1_1922 p r) (ec41470_3772_1_2616 p r)

private theorem ec41470_3772_1_2646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_732 (ec41470_3772_1_1922 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_732 (ec41470_3772_1_652 p) (ec41470_3772_1_1922 p r) (ec41470_3772_1_2616 p r)

private theorem ec41470_3772_1_2647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_652 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_732) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_732 (ec41470_3772_1_652 p) (ec41470_3772_1_1922 p r) (ec41470_3772_1_2616 p r)

private theorem ec41470_3772_1_2656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_196 p) ec41470_3772_1_1105 → @LE.le Real Real.instLE (ec41470_3772_1_652 p) (ec41470_3772_1_196 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1324 ec41470_3772_1_1105) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2082 p r (ec41470_3772_1_652 p) (ec41470_3772_1_196 p) ec41470_3772_1_1324 ec41470_3772_1_1105 (ec41470_3772_1_2647 p r)

private theorem ec41470_3772_1_2657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) ec41470_3772_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_697) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_697 ec41470_3772_1_77 (ec41470_3772_1_1913 p r) (ec41470_3772_1_2646 p r)

private theorem ec41470_3772_1_2658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_697) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_697 ec41470_3772_1_77 (ec41470_3772_1_1913 p r) (ec41470_3772_1_2646 p r)

private theorem ec41470_3772_1_2659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_697 (ec41470_3772_1_1913 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_697 ec41470_3772_1_77 (ec41470_3772_1_1913 p r) (ec41470_3772_1_2646 p r)

private theorem ec41470_3772_1_2661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_975 (ec41470_3772_1_2073 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_975 (ec41470_3772_1_716 p) (ec41470_3772_1_2073 p r) (ec41470_3772_1_2622 p r)

private theorem ec41470_3772_1_2662 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_716 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_975) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_975 (ec41470_3772_1_716 p) (ec41470_3772_1_2073 p r) (ec41470_3772_1_2622 p r)

private theorem ec41470_3772_1_2663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_716 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_975) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_975 (ec41470_3772_1_716 p) (ec41470_3772_1_2073 p r) (ec41470_3772_1_2622 p r)

private theorem ec41470_3772_1_2668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) ec41470_3772_1_130 ec41470_3772_1_1194 → @Eq Real ec41470_3772_1_77 ec41470_3772_1_130 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1300 ec41470_3772_1_1194) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2087 p r ec41470_3772_1_77 ec41470_3772_1_130 ec41470_3772_1_1300 ec41470_3772_1_1194 (ec41470_3772_1_2658 p r)

private theorem ec41470_3772_1_2669 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_666) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_666 (ec41470_3772_1_118 p) (ec41470_3772_1_1905 p r) (ec41470_3772_1_2659 p r)

private theorem ec41470_3772_1_2670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (ec41470_3772_1_118 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_666) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_666 (ec41470_3772_1_118 p) (ec41470_3772_1_1905 p r) (ec41470_3772_1_2659 p r)

private theorem ec41470_3772_1_2671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_666 (ec41470_3772_1_1905 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_666 (ec41470_3772_1_118 p) (ec41470_3772_1_1905 p r) (ec41470_3772_1_2659 p r)

private theorem ec41470_3772_1_2677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_320 p)) ec41470_3772_1_1479 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_716 p) (ec41470_3772_1_320 p))) (Nat.add ec41470_3772_1_1471 ec41470_3772_1_1479) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2130 p r (ec41470_3772_1_716 p) (ec41470_3772_1_320 p) ec41470_3772_1_1471 ec41470_3772_1_1479 (ec41470_3772_1_2662 p r)

private theorem ec41470_3772_1_2688 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 11) (ec41470_3772_1_118 p)) (Nat.mul (nat_lit 11) ec41470_3772_1_1292) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2095 p r (nat_lit 11) (ec41470_3772_1_2670 p r)

private theorem ec41470_3772_1_2689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec41470_3772_1_118 p)) (Nat.mul (nat_lit 200) ec41470_3772_1_1292) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2095 p r (nat_lit 200) (ec41470_3772_1_2670 p r)

private theorem ec41470_3772_1_2690 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_180 p) ec41470_3772_1_1398 → @Eq Real (ec41470_3772_1_118 p) (ec41470_3772_1_180 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1288 ec41470_3772_1_1398) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2087 p r (ec41470_3772_1_118 p) (ec41470_3772_1_180 p) ec41470_3772_1_1288 ec41470_3772_1_1398 (ec41470_3772_1_2669 p r)

private theorem ec41470_3772_1_2691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_917 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_960) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_960 (ec41470_3772_1_917 p) (ec41470_3772_1_2069 p r) (ec41470_3772_1_2661 p r)

private theorem ec41470_3772_1_2692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_960 (ec41470_3772_1_2069 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_960 (ec41470_3772_1_917 p) (ec41470_3772_1_2069 p r) (ec41470_3772_1_2661 p r)

private theorem ec41470_3772_1_2693 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_917 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_960) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_960 (ec41470_3772_1_917 p) (ec41470_3772_1_2069 p r) (ec41470_3772_1_2661 p r)

private theorem ec41470_3772_1_2695 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_644 (ec41470_3772_1_1867 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_644 (ec41470_3772_1_748 p) (ec41470_3772_1_1867 p r) (ec41470_3772_1_2671 p r)

private theorem ec41470_3772_1_2696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (ec41470_3772_1_748 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_644) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_644 (ec41470_3772_1_748 p) (ec41470_3772_1_1867 p r) (ec41470_3772_1_2671 p r)

private theorem ec41470_3772_1_2697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_748 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_644) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_644 (ec41470_3772_1_748 p) (ec41470_3772_1_1867 p r) (ec41470_3772_1_2671 p r)

private theorem ec41470_3772_1_2708 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_748 p))) ec41470_3772_1_1281 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2079 p r (ec41470_3772_1_748 p) ec41470_3772_1_1281 (ec41470_3772_1_2696 p r)

private theorem ec41470_3772_1_2709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_415 p) ec41470_3772_1_1696 → @Eq Real (ec41470_3772_1_748 p) (ec41470_3772_1_415 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1279 ec41470_3772_1_1696) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2087 p r (ec41470_3772_1_748 p) (ec41470_3772_1_415 p) ec41470_3772_1_1279 ec41470_3772_1_1696 (ec41470_3772_1_2697 p r)

private theorem ec41470_3772_1_2710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_917 p) (ec41470_3772_1_861 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1742 ec41470_3772_1_1406) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2534 p r (ec41470_3772_1_2288 p r)

private theorem ec41470_3772_1_2712 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_603 (ec41470_3772_1_1847 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_603 (ec41470_3772_1_598 p) (ec41470_3772_1_1847 p r) (ec41470_3772_1_2695 p r)

private theorem ec41470_3772_1_2713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_598 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_603) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_603 (ec41470_3772_1_598 p) (ec41470_3772_1_1847 p r) (ec41470_3772_1_2695 p r)

private theorem ec41470_3772_1_2714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (ec41470_3772_1_598 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_603) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_603 (ec41470_3772_1_598 p) (ec41470_3772_1_1847 p r) (ec41470_3772_1_2695 p r)

private theorem ec41470_3772_1_2718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (ec41470_3772_1_84 p r) ec41470_3772_1_1345 → @LE.le Real Real.instLE (ec41470_3772_1_917 p) (ec41470_3772_1_84 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1463 ec41470_3772_1_1345) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2128 p r (ec41470_3772_1_917 p) (ec41470_3772_1_84 p r) ec41470_3772_1_1463 ec41470_3772_1_1345 (ec41470_3772_1_2693 p r)

private theorem ec41470_3772_1_2723 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_795 p) ec41470_3772_1_1252 → @Eq Real (ec41470_3772_1_795 p) (ec41470_3772_1_769 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1281 ec41470_3772_1_1252) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2081 p r (ec41470_3772_1_769 p) (ec41470_3772_1_795 p) ec41470_3772_1_1281 ec41470_3772_1_1252 (ec41470_3772_1_2708 p r)

private theorem ec41470_3772_1_2724 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1742 ec41470_3772_1_1406) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2710 p r (ec41470_3772_1_2099 p)

private theorem ec41470_3772_1_2725 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_176 p) ec41470_3772_1_1308 → @Eq Real (ec41470_3772_1_598 p) (ec41470_3772_1_176 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1270 ec41470_3772_1_1308) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2087 p r (ec41470_3772_1_598 p) (ec41470_3772_1_176 p) ec41470_3772_1_1270 ec41470_3772_1_1308 (ec41470_3772_1_2713 p r)

private theorem ec41470_3772_1_2726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_939 (ec41470_3772_1_2059 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_939 (ec41470_3772_1_1473 p) (ec41470_3772_1_2059 p r) (ec41470_3772_1_2692 p r)

private theorem ec41470_3772_1_2727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_1473 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_939) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_939 (ec41470_3772_1_1473 p) (ec41470_3772_1_2059 p r) (ec41470_3772_1_2692 p r)

private theorem ec41470_3772_1_2728 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_1473 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_939) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_939 (ec41470_3772_1_1473 p) (ec41470_3772_1_2059 p r) (ec41470_3772_1_2692 p r)

private theorem ec41470_3772_1_2729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_597 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_588) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_588 (ec41470_3772_1_597 p) (ec41470_3772_1_1825 p r) (ec41470_3772_1_2712 p r)

private theorem ec41470_3772_1_2730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_588 (ec41470_3772_1_1825 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_588 (ec41470_3772_1_597 p) (ec41470_3772_1_1825 p r) (ec41470_3772_1_2712 p r)

private theorem ec41470_3772_1_2731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (ec41470_3772_1_597 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_588) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_588 (ec41470_3772_1_597 p) (ec41470_3772_1_1825 p r) (ec41470_3772_1_2712 p r)

private theorem ec41470_3772_1_2738 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 4915199)) ec41470_3772_1_1830) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1830 Bool.false (nat_lit 4915199) (ec41470_3772_1_2724 p r)

private theorem ec41470_3772_1_2739 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_163 p) ec41470_3772_1_1314 → @Eq Real (ec41470_3772_1_597 p) (ec41470_3772_1_163 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1261 ec41470_3772_1_1314) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2087 p r (ec41470_3772_1_597 p) (ec41470_3772_1_163 p) ec41470_3772_1_1261 ec41470_3772_1_1314 (ec41470_3772_1_2729 p r)

private theorem ec41470_3772_1_2740 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_598 p) ec41470_3772_1_1271 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_597 p) (ec41470_3772_1_598 p)) (Nat.add ec41470_3772_1_1262 ec41470_3772_1_1271) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2085 p r (ec41470_3772_1_597 p) (ec41470_3772_1_598 p) ec41470_3772_1_1262 ec41470_3772_1_1271 (ec41470_3772_1_2731 p r)

private theorem ec41470_3772_1_2741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_795 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_559) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_559 (ec41470_3772_1_795 p) (ec41470_3772_1_1787 p r) (ec41470_3772_1_2730 p r)

private theorem ec41470_3772_1_2742 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_559 (ec41470_3772_1_1787 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_559 (ec41470_3772_1_795 p) (ec41470_3772_1_1787 p r) (ec41470_3772_1_2730 p r)

private theorem ec41470_3772_1_2743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (ec41470_3772_1_795 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_559) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_559 (ec41470_3772_1_795 p) (ec41470_3772_1_1787 p r) (ec41470_3772_1_2730 p r)

private theorem ec41470_3772_1_2748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (ec41470_3772_1_1334 p r) ec41470_3772_1_1491 → @LT.lt Real Real.instLT (ec41470_3772_1_1473 p) (ec41470_3772_1_1334 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1452 ec41470_3772_1_1491) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2124 p r (ec41470_3772_1_1473 p) (ec41470_3772_1_1334 p r) ec41470_3772_1_1452 ec41470_3772_1_1491 (ec41470_3772_1_2727 p r)

private theorem ec41470_3772_1_2754 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_918 (ec41470_3772_1_2055 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_918 (ec41470_3772_1_180 p) (ec41470_3772_1_2055 p r) (ec41470_3772_1_2726 p r)

private theorem ec41470_3772_1_2755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_180 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_918) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_918 (ec41470_3772_1_180 p) (ec41470_3772_1_2055 p r) (ec41470_3772_1_2726 p r)

private theorem ec41470_3772_1_2756 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_180 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_918) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_918 (ec41470_3772_1_180 p) (ec41470_3772_1_2055 p r) (ec41470_3772_1_2726 p r)

private theorem ec41470_3772_1_2757 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_1334 p r) (ec41470_3772_1_1306 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1490 ec41470_3772_1_1498) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2541 p r (ec41470_3772_1_2403 p r)

private theorem ec41470_3772_1_2758 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_67 p) (ec41470_3772_1_583 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1373 ec41470_3772_1_1393) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2539 p r (ec41470_3772_1_2410 p r)

private theorem ec41470_3772_1_2759 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1373 ec41470_3772_1_1393) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2758 p r (ec41470_3772_1_661 p)

private theorem ec41470_3772_1_2760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1490 ec41470_3772_1_1498) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2757 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3772_1_1306 p r)).2

private theorem ec41470_3772_1_2761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (ec41470_3772_1_84 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_532) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_532 (ec41470_3772_1_84 p r) (ec41470_3772_1_1761 p r) (ec41470_3772_1_2742 p r)

private theorem ec41470_3772_1_2762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_84 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_532) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_532 (ec41470_3772_1_84 p r) (ec41470_3772_1_1761 p r) (ec41470_3772_1_2742 p r)

private theorem ec41470_3772_1_2763 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_532 (ec41470_3772_1_1761 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_532 (ec41470_3772_1_84 p r) (ec41470_3772_1_1761 p r) (ec41470_3772_1_2742 p r)

private theorem ec41470_3772_1_2764 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 4915199)) ec41470_3772_1_1709) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1709 Bool.false (nat_lit 4915199) (ec41470_3772_1_2759 p r)

private theorem ec41470_3772_1_2766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_795 p)) ec41470_3772_1_1244 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_84 p r) (ec41470_3772_1_795 p))) (Nat.add ec41470_3772_1_1223 ec41470_3772_1_1244) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2083 p r (ec41470_3772_1_84 p r) (ec41470_3772_1_795 p) ec41470_3772_1_1223 ec41470_3772_1_1244 (ec41470_3772_1_2762 p r)

private theorem ec41470_3772_1_2767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (ec41470_3772_1_1113 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_510) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_510 (ec41470_3772_1_1113 p) (ec41470_3772_1_1592 p r) (ec41470_3772_1_2763 p r)

private theorem ec41470_3772_1_2768 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_510 (ec41470_3772_1_1592 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_510 (ec41470_3772_1_1113 p) (ec41470_3772_1_1592 p r) (ec41470_3772_1_2763 p r)

private theorem ec41470_3772_1_2769 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_1113 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_510) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_510 (ec41470_3772_1_1113 p) (ec41470_3772_1_1592 p r) (ec41470_3772_1_2763 p r)

private theorem ec41470_3772_1_2770 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3772_1_72 ec41470_3772_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1502 ec41470_3772_1_1485) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2433 p r (ec41470_3772_1_2561 p r)

private theorem ec41470_3772_1_2771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1502 ec41470_3772_1_1485) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2770 p r ec41470_3772_1_19

private theorem ec41470_3772_1_2773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec41470_3772_1_180 p))) (Nat.mul (nat_lit 300) ec41470_3772_1_1444) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2126 p r (ec41470_3772_1_180 p) ec41470_3772_1_1444 (nat_lit 300) (ec41470_3772_1_2756 p r)

private theorem ec41470_3772_1_2774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) ec41470_3772_1_77 ec41470_3772_1_1369 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_180 p) ec41470_3772_1_77) (Nat.add ec41470_3772_1_1447 ec41470_3772_1_1369) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2125 p r (ec41470_3772_1_180 p) ec41470_3772_1_77 ec41470_3772_1_1447 ec41470_3772_1_1369 (ec41470_3772_1_2755 p r)

private theorem ec41470_3772_1_2775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 76799)) ec41470_3772_1_1779) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1779 Bool.false (nat_lit 76799) (ec41470_3772_1_2760 p r)

private theorem ec41470_3772_1_2778 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_894 (ec41470_3772_1_2050 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_894 (ec41470_3772_1_67 p) (ec41470_3772_1_2050 p r) (ec41470_3772_1_2754 p r)

private theorem ec41470_3772_1_2779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_894) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_894 (ec41470_3772_1_67 p) (ec41470_3772_1_2050 p r) (ec41470_3772_1_2754 p r)

private theorem ec41470_3772_1_2780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_67 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_894) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_894 (ec41470_3772_1_67 p) (ec41470_3772_1_2050 p r) (ec41470_3772_1_2754 p r)

private theorem ec41470_3772_1_2781 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_434 (ec41470_3772_1_1535 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_434 ec41470_3772_1_69 (ec41470_3772_1_1535 p r) (ec41470_3772_1_2768 p r)

private theorem ec41470_3772_1_2782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) ec41470_3772_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_434) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_434 ec41470_3772_1_69 (ec41470_3772_1_1535 p r) (ec41470_3772_1_2768 p r)

private theorem ec41470_3772_1_2783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_434) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_434 ec41470_3772_1_69 (ec41470_3772_1_1535 p r) (ec41470_3772_1_2768 p r)

private theorem ec41470_3772_1_2784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) ec41470_3772_1_612 ec41470_3772_1_1143 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_1113 p) ec41470_3772_1_612) (Nat.add ec41470_3772_1_1213 ec41470_3772_1_1143) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2085 p r (ec41470_3772_1_1113 p) ec41470_3772_1_612 ec41470_3772_1_1213 ec41470_3772_1_1143 (ec41470_3772_1_2767 p r)

private theorem ec41470_3772_1_2785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1699 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1714 ec41470_3772_1_1699) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1714 ec41470_3772_1_1699 Bool.false Bool.false (ec41470_3772_1_2764 p r)

private theorem ec41470_3772_1_2786 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_916 p) ec41470_3772_1_1611 → @Eq Real (ec41470_3772_1_1113 p) (ec41470_3772_1_916 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1201 ec41470_3772_1_1611) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2087 p r (ec41470_3772_1_1113 p) (ec41470_3772_1_916 p) ec41470_3772_1_1201 ec41470_3772_1_1611 (ec41470_3772_1_2769 p r)

private theorem ec41470_3772_1_2789 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_583 p) (ec41470_3772_1_147 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1391 ec41470_3772_1_1379) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2525 p r (ec41470_3772_1_2519 p r)

private theorem ec41470_3772_1_2790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1391 ec41470_3772_1_1379) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2789 p r (ec41470_3772_1_481 p)

private theorem ec41470_3772_1_2792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 76799)) ec41470_3772_1_1780) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1780 Bool.false (nat_lit 76799) (ec41470_3772_1_2771 p r)

private theorem ec41470_3772_1_2793 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (ec41470_3772_1_624 p) ec41470_3772_1_1513 → @Eq Real (ec41470_3772_1_624 p) (ec41470_3772_1_275 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1453 ec41470_3772_1_1513) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2134 p r (ec41470_3772_1_275 p) (ec41470_3772_1_624 p) ec41470_3772_1_1453 ec41470_3772_1_1513 (ec41470_3772_1_2773 p r)

private theorem ec41470_3772_1_2794 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3772_1_69) (Nat.mul (nat_lit 256) ec41470_3772_1_1190) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2088 p r ec41470_3772_1_69 ec41470_3772_1_1190 (nat_lit 256) (ec41470_3772_1_2782 p r)

private theorem ec41470_3772_1_2796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_362) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_362 ec41470_3772_1_73 (ec41470_3772_1_1476 p r) (ec41470_3772_1_2781 p r)

private theorem ec41470_3772_1_2797 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_362 (ec41470_3772_1_1476 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_362 ec41470_3772_1_73 (ec41470_3772_1_1476 p r) (ec41470_3772_1_2781 p r)

private theorem ec41470_3772_1_2798 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) ec41470_3772_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_362) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_362 ec41470_3772_1_73 (ec41470_3772_1_1476 p r) (ec41470_3772_1_2781 p r)

private theorem ec41470_3772_1_2801 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 4915199)) ec41470_3772_1_1710) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1710 Bool.false (nat_lit 4915199) (ec41470_3772_1_2790 p r)

private theorem ec41470_3772_1_2802 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_68) ec41470_3772_1_1225 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_67 p) ec41470_3772_1_68)) (Nat.add ec41470_3772_1_1439 ec41470_3772_1_1225) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2130 p r (ec41470_3772_1_67 p) ec41470_3772_1_68 ec41470_3772_1_1439 ec41470_3772_1_1225 (ec41470_3772_1_2780 p r)

private theorem ec41470_3772_1_2803 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec41470_3772_1_73)) (Nat.mul (nat_lit 1) ec41470_3772_1_1176) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2089 p r ec41470_3772_1_73 ec41470_3772_1_1176 (nat_lit 1) (ec41470_3772_1_2796 p r)

private theorem ec41470_3772_1_2804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec41470_3772_1_73) (Nat.mul (nat_lit 4) ec41470_3772_1_1170) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2088 p r ec41470_3772_1_73 ec41470_3772_1_1170 (nat_lit 4) (ec41470_3772_1_2798 p r)

private theorem ec41470_3772_1_2805 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (ec41470_3772_1_935 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_314) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_314 (ec41470_3772_1_935 p r) (ec41470_3772_1_1140 p) (ec41470_3772_1_2797 p r)

private theorem ec41470_3772_1_2806 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_935 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_314) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_314 (ec41470_3772_1_935 p r) (ec41470_3772_1_1140 p) (ec41470_3772_1_2797 p r)

private theorem ec41470_3772_1_2807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_314 (ec41470_3772_1_1140 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_314 (ec41470_3772_1_935 p r) (ec41470_3772_1_1140 p) (ec41470_3772_1_2797 p r)

private theorem ec41470_3772_1_2808 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_869) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_869 (ec41470_3772_1_78 p) (ec41470_3772_1_2033 p r) (ec41470_3772_1_2778 p r)

private theorem ec41470_3772_1_2809 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_869 (ec41470_3772_1_2033 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_869 (ec41470_3772_1_78 p) (ec41470_3772_1_2033 p r) (ec41470_3772_1_2778 p r)

private theorem ec41470_3772_1_2810 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_78 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_869) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_869 (ec41470_3772_1_78 p) (ec41470_3772_1_2033 p r) (ec41470_3772_1_2778 p r)

private theorem ec41470_3772_1_2811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) ec41470_3772_1_587 ec41470_3772_1_1125 → @Eq Real ec41470_3772_1_73 ec41470_3772_1_587 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1176 ec41470_3772_1_1125) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2087 p r ec41470_3772_1_73 ec41470_3772_1_587 ec41470_3772_1_1176 ec41470_3772_1_1125 (ec41470_3772_1_2796 p r)

private theorem ec41470_3772_1_2812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3772_1_654 p) (ec41470_3772_1_78 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1351 ec41470_3772_1_1385) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2606 p r (ec41470_3772_1_2478 p r)

private theorem ec41470_3772_1_2813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1351 ec41470_3772_1_1385) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2812 p r (ec41470_3772_1_1015 p)

private theorem ec41470_3772_1_2814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1724 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1783 ec41470_3772_1_1724) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1783 ec41470_3772_1_1724 Bool.false Bool.false (ec41470_3772_1_2792 p r)

private theorem ec41470_3772_1_2817 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1865 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1713 ec41470_3772_1_1865) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1713 ec41470_3772_1_1865 Bool.false Bool.false (ec41470_3772_1_2801 p r)

private theorem ec41470_3772_1_2818 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_180 p) ec41470_3772_1_77) (Nat.add ec41470_3772_1_1398 ec41470_3772_1_1307) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2389 p r (ec41470_3772_1_2657 p r)

private theorem ec41470_3772_1_2819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_175 (ec41470_3772_1_984 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_175 ec41470_3772_1_68 (ec41470_3772_1_984 p) (ec41470_3772_1_2807 p r)

private theorem ec41470_3772_1_2820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) ec41470_3772_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_175) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_175 ec41470_3772_1_68 (ec41470_3772_1_984 p) (ec41470_3772_1_2807 p r)

private theorem ec41470_3772_1_2821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_175) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_175 ec41470_3772_1_68 (ec41470_3772_1_984 p) (ec41470_3772_1_2807 p r)

private theorem ec41470_3772_1_2823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_69) ec41470_3772_1_1198 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3772_1_153 ec41470_3772_1_69)) (Nat.add ec41470_3772_1_1195 ec41470_3772_1_1198) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2083 p r ec41470_3772_1_153 ec41470_3772_1_69 ec41470_3772_1_1195 ec41470_3772_1_1198 (ec41470_3772_1_2803 p r)

private theorem ec41470_3772_1_2824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_1293 p) ec41470_3772_1_1540 → @LE.le Real Real.instLE (ec41470_3772_1_935 p r) (ec41470_3772_1_1293 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1164 ec41470_3772_1_1540) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2082 p r (ec41470_3772_1_935 p r) (ec41470_3772_1_1293 p) ec41470_3772_1_1164 ec41470_3772_1_1540 (ec41470_3772_1_2806 p r)

private theorem ec41470_3772_1_2826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 4915199999)) ec41470_3772_1_1702) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1702 Bool.false (nat_lit 4915199999) (ec41470_3772_1_2813 p r)

private theorem ec41470_3772_1_2827 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec41470_3772_1_78 p))) (Nat.mul (nat_lit 1000) ec41470_3772_1_1426) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2126 p r (ec41470_3772_1_78 p) ec41470_3772_1_1426 (nat_lit 1000) (ec41470_3772_1_2810 p r)

private theorem ec41470_3772_1_2828 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_587) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_93) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_93 ec41470_3772_1_587 (ec41470_3772_1_617 p) (ec41470_3772_1_2819 p r)

private theorem ec41470_3772_1_2829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_93 (ec41470_3772_1_617 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_93 ec41470_3772_1_587 (ec41470_3772_1_617 p) (ec41470_3772_1_2819 p r)

private theorem ec41470_3772_1_2830 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) ec41470_3772_1_587 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_93) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_93 ec41470_3772_1_587 (ec41470_3772_1_617 p) (ec41470_3772_1_2819 p r)

private theorem ec41470_3772_1_2832 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_831 (ec41470_3772_1_2012 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_831 (ec41470_3772_1_583 p) (ec41470_3772_1_2012 p r) (ec41470_3772_1_2809 p r)

private theorem ec41470_3772_1_2833 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_583 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_831) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_831 (ec41470_3772_1_583 p) (ec41470_3772_1_2012 p r) (ec41470_3772_1_2809 p r)

private theorem ec41470_3772_1_2834 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_583 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_831) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_831 (ec41470_3772_1_583 p) (ec41470_3772_1_2012 p r) (ec41470_3772_1_2809 p r)

private theorem ec41470_3772_1_2835 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_118 p) (ec41470_3772_1_180 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1288 ec41470_3772_1_1398) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2690 p r (ec41470_3772_1_2341 p r)

private theorem ec41470_3772_1_2836 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1288 ec41470_3772_1_1398) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2835 p r (ec41470_3772_1_522 p)

private theorem ec41470_3772_1_2840 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) ec41470_3772_1_20 ec41470_3772_1_403 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2076 p r ec41470_3772_1_20 (ec41470_3772_1_196 p) ec41470_3772_1_403 (ec41470_3772_1_2829 p r)

private theorem ec41470_3772_1_2841 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (ec41470_3772_1_196 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 ec41470_3772_1_20) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r ec41470_3772_1_20 (ec41470_3772_1_196 p) ec41470_3772_1_403 (ec41470_3772_1_2829 p r)

private theorem ec41470_3772_1_2842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_196 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 ec41470_3772_1_20) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r ec41470_3772_1_20 (ec41470_3772_1_196 p) ec41470_3772_1_403 (ec41470_3772_1_2829 p r)

private theorem ec41470_3772_1_2843 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_3772_1_587)) (Nat.mul (nat_lit 100) ec41470_3772_1_1133) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2094 p r (nat_lit 100) (ec41470_3772_1_2828 p r)

private theorem ec41470_3772_1_2844 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec41470_3772_1_587) (Nat.mul (nat_lit 1) ec41470_3772_1_1125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2088 p r ec41470_3772_1_587 ec41470_3772_1_1125 (nat_lit 1) (ec41470_3772_1_2830 p r)

private theorem ec41470_3772_1_2845 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_3772_1_587)) (Nat.mul (nat_lit 594) ec41470_3772_1_1133) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2094 p r (nat_lit 594) (ec41470_3772_1_2828 p r)

private theorem ec41470_3772_1_2846 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_654 p) (ec41470_3772_1_593 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1360 ec41470_3772_1_1353) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2576 p r (ec41470_3772_1_2584 p r)

private theorem ec41470_3772_1_2847 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1360 ec41470_3772_1_1353) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2846 p r (ec41470_3772_1_621 p)

private theorem ec41470_3772_1_2848 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (ec41470_3772_1_583 p) ec41470_3772_1_1419 → @Eq Real (ec41470_3772_1_583 p) (ec41470_3772_1_147 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1436 ec41470_3772_1_1419) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2134 p r (ec41470_3772_1_147 p) (ec41470_3772_1_583 p) ec41470_3772_1_1436 ec41470_3772_1_1419 (ec41470_3772_1_2827 p r)

private theorem ec41470_3772_1_2850 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 1037107199)) ec41470_3772_1_1691) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1691 Bool.false (nat_lit 1037107199) (ec41470_3772_1_2836 p r)

private theorem ec41470_3772_1_2852 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (ec41470_3772_1_67 p) ec41470_3772_1_1438 → @Eq Real (ec41470_3772_1_67 p) (ec41470_3772_1_583 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1417 ec41470_3772_1_1438) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2134 p r (ec41470_3772_1_583 p) (ec41470_3772_1_67 p) ec41470_3772_1_1417 ec41470_3772_1_1438 (ec41470_3772_1_2834 p r)

private theorem ec41470_3772_1_2855 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1064 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2075 p r (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 237684487542430331162693712851077693440)) (ec41470_3772_1_2840 p r)

private theorem ec41470_3772_1_2856 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r)) ec41470_3772_1_128 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1064 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2074 p r (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 237684487542430331162693712851077693440)) (ec41470_3772_1_2840 p r)

private theorem ec41470_3772_1_2857 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_196 p))) ec41470_3772_1_1105 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2079 p r (ec41470_3772_1_196 p) ec41470_3772_1_1105 (ec41470_3772_1_2841 p r)

private theorem ec41470_3772_1_2858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec41470_3772_1_196 p))) (Nat.mul (nat_lit 10000) ec41470_3772_1_1112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2089 p r (ec41470_3772_1_196 p) ec41470_3772_1_1112 (nat_lit 10000) (ec41470_3772_1_2842 p r)

private theorem ec41470_3772_1_2859 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) ec41470_3772_1_208 ec41470_3772_1_1107 → @LT.lt Real Real.instLT ec41470_3772_1_606 ec41470_3772_1_208 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1142 ec41470_3772_1_1107) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2086 p r ec41470_3772_1_606 ec41470_3772_1_208 ec41470_3772_1_1142 ec41470_3772_1_1107 (ec41470_3772_1_2843 p r)

private theorem ec41470_3772_1_2860 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) ec41470_3772_1_129 ec41470_3772_1_1211 → @LE.le Real Real.instLE ec41470_3772_1_615 ec41470_3772_1_129 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1146 ec41470_3772_1_1211) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2082 p r ec41470_3772_1_615 ec41470_3772_1_129 ec41470_3772_1_1146 ec41470_3772_1_1211 (ec41470_3772_1_2845 p r)

private theorem ec41470_3772_1_2861 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 4915199999)) ec41470_3772_1_1692) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1692 Bool.false (nat_lit 4915199999) (ec41470_3772_1_2847 p r)

private theorem ec41470_3772_1_2862 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_593 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_807) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_807 (ec41470_3772_1_593 p) (ec41470_3772_1_2002 p r) (ec41470_3772_1_2832 p r)

private theorem ec41470_3772_1_2863 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_807 (ec41470_3772_1_2002 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_807 (ec41470_3772_1_593 p) (ec41470_3772_1_2002 p r) (ec41470_3772_1_2832 p r)

private theorem ec41470_3772_1_2864 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_593 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_807) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_807 (ec41470_3772_1_593 p) (ec41470_3772_1_2002 p r) (ec41470_3772_1_2832 p r)

private theorem ec41470_3772_1_2868 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec41470_3772_1_128)) (Nat.mul (nat_lit 18446744073709551616) ec41470_3772_1_1078) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2089 p r ec41470_3772_1_128 ec41470_3772_1_1078 (nat_lit 18446744073709551616) (ec41470_3772_1_2855 p r)

private theorem ec41470_3772_1_2869 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec41470_3772_1_128) (Nat.mul (nat_lit 70) ec41470_3772_1_1072) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2092 p r (nat_lit 70) (ec41470_3772_1_2856 p r)

private theorem ec41470_3772_1_2870 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_3772_1_128) (Nat.mul (nat_lit 1048576) ec41470_3772_1_1072) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2092 p r (nat_lit 1048576) (ec41470_3772_1_2856 p r)

private theorem ec41470_3772_1_2871 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_320 p) ec41470_3772_1_1427 → @Eq Real (ec41470_3772_1_320 p) (ec41470_3772_1_219 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1105 ec41470_3772_1_1427) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2081 p r (ec41470_3772_1_219 p) (ec41470_3772_1_320 p) ec41470_3772_1_1105 ec41470_3772_1_1427 (ec41470_3772_1_2857 p r)

private theorem ec41470_3772_1_2872 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_626 p) ec41470_3772_1_1445 → @Eq Real (ec41470_3772_1_626 p) (ec41470_3772_1_287 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1126 ec41470_3772_1_1445) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2081 p r (ec41470_3772_1_287 p) (ec41470_3772_1_626 p) ec41470_3772_1_1126 ec41470_3772_1_1445 (ec41470_3772_1_2858 p r)

private theorem ec41470_3772_1_2877 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_128 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add (nat_lit 0) ec41470_3772_1_1072) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2086 p r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_128 (nat_lit 0) ec41470_3772_1_1072 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3772_1_2077 p r)) (ec41470_3772_1_2856 p r)

private theorem ec41470_3772_1_2878 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add (nat_lit 0) ec41470_3772_1_1072) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2877 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec41470_3772_1_2879 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) ec41470_3772_1_233 ec41470_3772_1_1189 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_593 p) ec41470_3772_1_233) (Nat.add ec41470_3772_1_1407 ec41470_3772_1_1189) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2125 p r (ec41470_3772_1_593 p) ec41470_3772_1_233 ec41470_3772_1_1407 ec41470_3772_1_1189 (ec41470_3772_1_2862 p r)

private theorem ec41470_3772_1_2881 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (ec41470_3772_1_654 p) ec41470_3772_1_1403 → @Eq Real (ec41470_3772_1_654 p) (ec41470_3772_1_593 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1412 ec41470_3772_1_1403) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2134 p r (ec41470_3772_1_593 p) (ec41470_3772_1_654 p) ec41470_3772_1_1412 ec41470_3772_1_1403 (ec41470_3772_1_2864 p r)

private theorem ec41470_3772_1_2884 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_595 p) ec41470_3772_1_1347 → @LT.lt Real Real.instLT ec41470_3772_1_214 (ec41470_3772_1_595 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1114 ec41470_3772_1_1347) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2086 p r ec41470_3772_1_214 (ec41470_3772_1_595 p) ec41470_3772_1_1114 ec41470_3772_1_1347 (ec41470_3772_1_2868 p r)

private theorem ec41470_3772_1_2886 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_624 p) (ec41470_3772_1_275 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1453 ec41470_3772_1_1513) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2793 p r (ec41470_3772_1_2215 p r)

private theorem ec41470_3772_1_2887 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1453 ec41470_3772_1_1513) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2886 p r (ec41470_3772_1_526 p)

private theorem ec41470_3772_1_2890 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_654 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_785) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_785 (ec41470_3772_1_654 p) (ec41470_3772_1_1990 p r) (ec41470_3772_1_2863 p r)

private theorem ec41470_3772_1_2891 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_785 (ec41470_3772_1_1990 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_785 (ec41470_3772_1_654 p) (ec41470_3772_1_1990 p r) (ec41470_3772_1_2863 p r)

private theorem ec41470_3772_1_2892 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_654 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_785) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_785 (ec41470_3772_1_654 p) (ec41470_3772_1_1990 p r) (ec41470_3772_1_2863 p r)

private theorem ec41470_3772_1_2895 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3772_1_917 p) (ec41470_3772_1_84 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1409 ec41470_3772_1_1222) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2326 p r (ec41470_3772_1_2761 p r)

private theorem ec41470_3772_1_2897 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 59421121885607582781004275696474247423)) ec41470_3772_1_1109) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1109 Bool.true (nat_lit 59421121885607582781004275696474247423) (ec41470_3772_1_2878 p r)

private theorem ec41470_3772_1_2905 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1409 ec41470_3772_1_1222) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2895 p r (ec41470_3772_1_2100 p r)

private theorem ec41470_3772_1_2906 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 8388607)) ec41470_3772_1_1773) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1773 Bool.false (nat_lit 8388607) (ec41470_3772_1_2887 p r)

private theorem ec41470_3772_1_2907 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_626 p) (ec41470_3772_1_287 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1126 ec41470_3772_1_1445) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2872 p r (ec41470_3772_1_2074 p r ec41470_3772_1_1027 (ec41470_3772_1_626 p) (ec41470_3772_1_2068 p r) (ec41470_3772_1_2078 p r))

private theorem ec41470_3772_1_2908 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1126 ec41470_3772_1_1445) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2907 p r (ec41470_3772_1_525 p)

private theorem ec41470_3772_1_2909 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1507 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1138 ec41470_3772_1_1507) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1138 ec41470_3772_1_1507 Bool.true Bool.true (ec41470_3772_1_2897 p r)

private theorem ec41470_3772_1_2910 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (ec41470_3772_1_78 p) ec41470_3772_1_1428 → @LE.le Real Real.instLE (ec41470_3772_1_654 p) (ec41470_3772_1_78 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1404 ec41470_3772_1_1428) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2128 p r (ec41470_3772_1_654 p) (ec41470_3772_1_78 p) ec41470_3772_1_1404 ec41470_3772_1_1428 (ec41470_3772_1_2892 p r)

private theorem ec41470_3772_1_2912 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_595 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_764) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_764 (ec41470_3772_1_595 p) (ec41470_3772_1_1979 p r) (ec41470_3772_1_2891 p r)

private theorem ec41470_3772_1_2913 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_764 (ec41470_3772_1_1979 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_764 (ec41470_3772_1_595 p) (ec41470_3772_1_1979 p r) (ec41470_3772_1_2891 p r)

private theorem ec41470_3772_1_2914 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_595 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_764) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_764 (ec41470_3772_1_595 p) (ec41470_3772_1_1979 p r) (ec41470_3772_1_2891 p r)

private theorem ec41470_3772_1_2916 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_652 p) (ec41470_3772_1_595 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1340 ec41470_3772_1_1327) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2644 p r (ec41470_3772_1_2645 p r)

private theorem ec41470_3772_1_2917 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1340 ec41470_3772_1_1327) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2916 p r (ec41470_3772_1_620 p)

private theorem ec41470_3772_1_2920 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 4915199)) ec41470_3772_1_1672) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1672 Bool.false (nat_lit 4915199) (ec41470_3772_1_2905 p r)

private theorem ec41470_3772_1_2922 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 322122547199999)) ec41470_3772_1_1660) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1660 Bool.false (nat_lit 322122547199999) (ec41470_3772_1_2908 p r)

private theorem ec41470_3772_1_2925 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1727 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1775 ec41470_3772_1_1727) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1775 ec41470_3772_1_1727 Bool.false Bool.false (ec41470_3772_1_2906 p r)

private theorem ec41470_3772_1_2927 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 3221225471995084799)) ec41470_3772_1_1671) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1671 Bool.false (nat_lit 3221225471995084799) (ec41470_3772_1_2917 p r)

private theorem ec41470_3772_1_2928 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) ec41470_3772_1_233 ec41470_3772_1_1189 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_595 p) ec41470_3772_1_233) (Nat.add ec41470_3772_1_1395 ec41470_3772_1_1189) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2125 p r (ec41470_3772_1_595 p) ec41470_3772_1_233 ec41470_3772_1_1395 ec41470_3772_1_1189 (ec41470_3772_1_2912 p r)

private theorem ec41470_3772_1_2930 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (ec41470_3772_1_652 p) ec41470_3772_1_1384 → @Eq Real (ec41470_3772_1_652 p) (ec41470_3772_1_595 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1392 ec41470_3772_1_1384) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2134 p r (ec41470_3772_1_595 p) (ec41470_3772_1_652 p) ec41470_3772_1_1392 ec41470_3772_1_1384 (ec41470_3772_1_2914 p r)

private theorem ec41470_3772_1_2931 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1756 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1683 ec41470_3772_1_1756) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1683 ec41470_3772_1_1756 Bool.false Bool.false (ec41470_3772_1_2920 p r)

private theorem ec41470_3772_1_2932 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_652 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_733) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_733 (ec41470_3772_1_652 p) (ec41470_3772_1_1956 p r) (ec41470_3772_1_2913 p r)

private theorem ec41470_3772_1_2933 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_733 (ec41470_3772_1_1956 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_733 (ec41470_3772_1_652 p) (ec41470_3772_1_1956 p r) (ec41470_3772_1_2913 p r)

private theorem ec41470_3772_1_2934 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_652 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_733) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_733 (ec41470_3772_1_652 p) (ec41470_3772_1_1956 p r) (ec41470_3772_1_2913 p r)

private theorem ec41470_3772_1_2936 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_3772_1_1473 p) (ec41470_3772_1_1334 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1452 ec41470_3772_1_1491) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2748 p r (ec41470_3772_1_2504 p r)

private theorem ec41470_3772_1_2937 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_716 p) (ec41470_3772_1_320 p))) (Nat.add ec41470_3772_1_1471 ec41470_3772_1_1479) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2677 p r (ec41470_3772_1_2623 p r)

private theorem ec41470_3772_1_2938 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1698 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1684 ec41470_3772_1_1698) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1684 ec41470_3772_1_1698 Bool.false Bool.false (ec41470_3772_1_2927 p r)

private theorem ec41470_3772_1_2939 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_320 p) (ec41470_3772_1_219 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1105 ec41470_3772_1_1427) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2871 p r (ec41470_3772_1_2074 p r ec41470_3772_1_983 (ec41470_3772_1_320 p) (ec41470_3772_1_2060 p r) (ec41470_3772_1_2173 p r))

private theorem ec41470_3772_1_2940 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1105 ec41470_3772_1_1427) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2939 p r (ec41470_3772_1_200 p)

private theorem ec41470_3772_1_2943 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (ec41470_3772_1_196 p) ec41470_3772_1_1182 → @LE.le Real Real.instLE (ec41470_3772_1_652 p) (ec41470_3772_1_196 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1383 ec41470_3772_1_1182) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2128 p r (ec41470_3772_1_652 p) (ec41470_3772_1_196 p) ec41470_3772_1_1383 ec41470_3772_1_1182 (ec41470_3772_1_2934 p r)

private theorem ec41470_3772_1_2946 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) ec41470_3772_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_692) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_692 ec41470_3772_1_77 (ec41470_3772_1_1949 p r) (ec41470_3772_1_2933 p r)

private theorem ec41470_3772_1_2947 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_692) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_692 ec41470_3772_1_77 (ec41470_3772_1_1949 p r) (ec41470_3772_1_2933 p r)

private theorem ec41470_3772_1_2948 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_692 (ec41470_3772_1_1949 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_692 ec41470_3772_1_77 (ec41470_3772_1_1949 p r) (ec41470_3772_1_2933 p r)

private theorem ec41470_3772_1_2949 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 4915199)) ec41470_3772_1_1644) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1644 Bool.false (nat_lit 4915199) (ec41470_3772_1_2940 p r)

private theorem ec41470_3772_1_2950 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (ec41470_3772_1_917 p) ec41470_3772_1_1461 → @Eq Real (ec41470_3772_1_917 p) (ec41470_3772_1_861 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1768 ec41470_3772_1_1461) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2134 p r (ec41470_3772_1_861 p) (ec41470_3772_1_917 p) ec41470_3772_1_1768 ec41470_3772_1_1461 (ec41470_3772_1_2937 p r)

private theorem ec41470_3772_1_2953 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1735 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1654 ec41470_3772_1_1735) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1654 ec41470_3772_1_1735 Bool.false Bool.false (ec41470_3772_1_2949 p r)

private theorem ec41470_3772_1_2954 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) ec41470_3772_1_130 ec41470_3772_1_1309 → @Eq Real ec41470_3772_1_77 ec41470_3772_1_130 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1374 ec41470_3772_1_1309) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2132 p r ec41470_3772_1_77 ec41470_3772_1_130 ec41470_3772_1_1374 ec41470_3772_1_1309 (ec41470_3772_1_2947 p r)

private theorem ec41470_3772_1_2955 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_667 (ec41470_3772_1_1935 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_667 (ec41470_3772_1_748 p) (ec41470_3772_1_1935 p r) (ec41470_3772_1_2948 p r)

private theorem ec41470_3772_1_2956 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_748 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_667) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_667 (ec41470_3772_1_748 p) (ec41470_3772_1_1935 p r) (ec41470_3772_1_2948 p r)

private theorem ec41470_3772_1_2957 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_748 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_667) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_667 (ec41470_3772_1_748 p) (ec41470_3772_1_1935 p r) (ec41470_3772_1_2948 p r)

private theorem ec41470_3772_1_2960 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_67 p) ec41470_3772_1_68)) (Nat.add ec41470_3772_1_1396 ec41470_3772_1_1152) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2453 p r (ec41470_3772_1_2821 p r)

private theorem ec41470_3772_1_2962 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_748 p))) ec41470_3772_1_1356 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2131 p r (ec41470_3772_1_748 p) ec41470_3772_1_1356 (ec41470_3772_1_2957 p r)

private theorem ec41470_3772_1_2963 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (ec41470_3772_1_415 p) ec41470_3772_1_1728 → @Eq Real (ec41470_3772_1_748 p) (ec41470_3772_1_415 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1357 ec41470_3772_1_1728) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2132 p r (ec41470_3772_1_748 p) (ec41470_3772_1_415 p) ec41470_3772_1_1357 ec41470_3772_1_1728 (ec41470_3772_1_2956 p r)

private theorem ec41470_3772_1_2964 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_795 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_645) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_645 (ec41470_3772_1_795 p) (ec41470_3772_1_1925 p r) (ec41470_3772_1_2955 p r)

private theorem ec41470_3772_1_2965 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_645 (ec41470_3772_1_1925 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_645 (ec41470_3772_1_795 p) (ec41470_3772_1_1925 p r) (ec41470_3772_1_2955 p r)

private theorem ec41470_3772_1_2966 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_795 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_645) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_645 (ec41470_3772_1_795 p) (ec41470_3772_1_1925 p r) (ec41470_3772_1_2955 p r)

private theorem ec41470_3772_1_2967 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_716 p) ec41470_3772_1_1420 → @Eq Real (ec41470_3772_1_716 p) (ec41470_3772_1_293 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1628 ec41470_3772_1_1420) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2081 p r (ec41470_3772_1_293 p) (ec41470_3772_1_716 p) ec41470_3772_1_1628 ec41470_3772_1_1420 (ec41470_3772_1_2960 p r)

private theorem ec41470_3772_1_2970 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (ec41470_3772_1_795 p) ec41470_3772_1_1352 → @Eq Real (ec41470_3772_1_795 p) (ec41470_3772_1_769 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1356 ec41470_3772_1_1352) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2134 p r (ec41470_3772_1_769 p) (ec41470_3772_1_795 p) ec41470_3772_1_1356 ec41470_3772_1_1352 (ec41470_3772_1_2962 p r)

private theorem ec41470_3772_1_2972 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_84 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_619) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_619 (ec41470_3772_1_84 p r) (ec41470_3772_1_1916 p r) (ec41470_3772_1_2965 p r)

private theorem ec41470_3772_1_2973 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_84 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_619) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_619 (ec41470_3772_1_84 p r) (ec41470_3772_1_1916 p r) (ec41470_3772_1_2965 p r)

private theorem ec41470_3772_1_2974 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_619 (ec41470_3772_1_1916 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_619 (ec41470_3772_1_84 p r) (ec41470_3772_1_1916 p r) (ec41470_3772_1_2965 p r)

private theorem ec41470_3772_1_2979 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_598 p) (ec41470_3772_1_176 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1270 ec41470_3772_1_1308) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2725 p r (ec41470_3772_1_2689 p r)

private theorem ec41470_3772_1_2980 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1270 ec41470_3772_1_1308) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2979 p r (ec41470_3772_1_489 p)

private theorem ec41470_3772_1_2986 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_795 p)) ec41470_3772_1_1350 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_84 p r) (ec41470_3772_1_795 p))) (Nat.add ec41470_3772_1_1346 ec41470_3772_1_1350) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2130 p r (ec41470_3772_1_84 p r) (ec41470_3772_1_795 p) ec41470_3772_1_1346 ec41470_3772_1_1350 (ec41470_3772_1_2973 p r)

private theorem ec41470_3772_1_2987 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 4915199)) ec41470_3772_1_1636) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1636 Bool.false (nat_lit 4915199) (ec41470_3772_1_2980 p r)

private theorem ec41470_3772_1_2988 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_1092 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_590) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_590 (ec41470_3772_1_1092 p) (ec41470_3772_1_1879 p r) (ec41470_3772_1_2974 p r)

private theorem ec41470_3772_1_2989 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_590 (ec41470_3772_1_1879 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_590 (ec41470_3772_1_1092 p) (ec41470_3772_1_1879 p r) (ec41470_3772_1_2974 p r)

private theorem ec41470_3772_1_2990 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_1092 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_590) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_590 (ec41470_3772_1_1092 p) (ec41470_3772_1_1879 p r) (ec41470_3772_1_2974 p r)

private theorem ec41470_3772_1_2991 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_597 p) (ec41470_3772_1_163 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1261 ec41470_3772_1_1314) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2739 p r (ec41470_3772_1_2688 p r)

private theorem ec41470_3772_1_2992 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1261 ec41470_3772_1_1314) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2991 p r (ec41470_3772_1_488 p)

private theorem ec41470_3772_1_2993 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1614 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1647 ec41470_3772_1_1614) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1647 ec41470_3772_1_1614 Bool.false Bool.false (ec41470_3772_1_2987 p r)

private theorem ec41470_3772_1_2994 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 4915199)) ec41470_3772_1_1626) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1626 Bool.false (nat_lit 4915199) (ec41470_3772_1_2992 p r)

private theorem ec41470_3772_1_2995 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_597 p) (ec41470_3772_1_598 p)) (Nat.add ec41470_3772_1_1262 ec41470_3772_1_1271) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2740 p r (ec41470_3772_1_2714 p r)

private theorem ec41470_3772_1_2996 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_1092 p))) ec41470_3772_1_1326 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2131 p r (ec41470_3772_1_1092 p) ec41470_3772_1_1326 (ec41470_3772_1_2990 p r)

private theorem ec41470_3772_1_2997 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec41470_3772_1_1092 p))) (Nat.mul (nat_lit 2) ec41470_3772_1_1333) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2126 p r (ec41470_3772_1_1092 p) ec41470_3772_1_1333 (nat_lit 2) (ec41470_3772_1_2988 p r)

private theorem ec41470_3772_1_2998 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) ec41470_3772_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_572) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_572 ec41470_3772_1_69 (ec41470_3772_1_1869 p r) (ec41470_3772_1_2989 p r)

private theorem ec41470_3772_1_2999 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_572) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_572 ec41470_3772_1_69 (ec41470_3772_1_1869 p r) (ec41470_3772_1_2989 p r)

private theorem ec41470_3772_1_3000 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_572 (ec41470_3772_1_1869 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_572 ec41470_3772_1_69 (ec41470_3772_1_1869 p r) (ec41470_3772_1_2989 p r)

private theorem ec41470_3772_1_3001 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1836 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1639 ec41470_3772_1_1836) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1639 ec41470_3772_1_1836 Bool.false Bool.false (ec41470_3772_1_2994 p r)

private theorem ec41470_3772_1_3002 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_795 p) (ec41470_3772_1_769 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1281 ec41470_3772_1_1252) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2723 p r (ec41470_3772_1_2743 p r)

private theorem ec41470_3772_1_3003 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1281 ec41470_3772_1_1252) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3002 p r (ec41470_3772_1_768 p)

private theorem ec41470_3772_1_3004 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (ec41470_3772_1_1301 p) ec41470_3772_1_1263 → @Eq Real (ec41470_3772_1_1301 p) (ec41470_3772_1_1103 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1326 ec41470_3772_1_1263) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2134 p r (ec41470_3772_1_1103 p) (ec41470_3772_1_1301 p) ec41470_3772_1_1326 ec41470_3772_1_1263 (ec41470_3772_1_2996 p r)

private theorem ec41470_3772_1_3005 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3772_1_69) (Nat.mul (nat_lit 256) ec41470_3772_1_1313) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2129 p r ec41470_3772_1_69 ec41470_3772_1_1313 (nat_lit 256) (ec41470_3772_1_2998 p r)

private theorem ec41470_3772_1_3006 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) ec41470_3772_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_547) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_547 ec41470_3772_1_73 (ec41470_3772_1_1860 p r) (ec41470_3772_1_3000 p r)

private theorem ec41470_3772_1_3007 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_547 (ec41470_3772_1_1860 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_547 ec41470_3772_1_73 (ec41470_3772_1_1860 p r) (ec41470_3772_1_3000 p r)

private theorem ec41470_3772_1_3008 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_547) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_547 ec41470_3772_1_73 (ec41470_3772_1_1860 p r) (ec41470_3772_1_3000 p r)

private theorem ec41470_3772_1_3009 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 4915199)) ec41470_3772_1_1606) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1606 Bool.false (nat_lit 4915199) (ec41470_3772_1_3003 p r)

private theorem ec41470_3772_1_3010 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_593 p) ec41470_3772_1_233) (Nat.add ec41470_3772_1_1359 ec41470_3772_1_1115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2574 p r (ec41470_3772_1_2870 p r)

private theorem ec41470_3772_1_3013 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3772_1_77 ec41470_3772_1_130 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1300 ec41470_3772_1_1194) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2668 p r (ec41470_3772_1_2804 p r)

private theorem ec41470_3772_1_3014 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1300 ec41470_3772_1_1194) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3013 p r ec41470_3772_1_229

private theorem ec41470_3772_1_3015 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_716 p) (ec41470_3772_1_293 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1628 ec41470_3772_1_1420) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2967 p r (ec41470_3772_1_2243 p r)

private theorem ec41470_3772_1_3017 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1628 ec41470_3772_1_1420) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3015 p r (ec41470_3772_1_1673 p)

private theorem ec41470_3772_1_3018 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec41470_3772_1_73) (Nat.mul (nat_lit 4) ec41470_3772_1_1294) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2129 p r ec41470_3772_1_73 ec41470_3772_1_1294 (nat_lit 4) (ec41470_3772_1_3006 p r)

private theorem ec41470_3772_1_3019 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec41470_3772_1_73)) (Nat.mul (nat_lit 1) ec41470_3772_1_1290) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2126 p r ec41470_3772_1_73 ec41470_3772_1_1290 (nat_lit 1) (ec41470_3772_1_3008 p r)

private theorem ec41470_3772_1_3020 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) ec41470_3772_1_587 ec41470_3772_1_1209 → @Eq Real ec41470_3772_1_73 ec41470_3772_1_587 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1290 ec41470_3772_1_1209) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2132 p r ec41470_3772_1_73 ec41470_3772_1_587 ec41470_3772_1_1290 ec41470_3772_1_1209 (ec41470_3772_1_3008 p r)

private theorem ec41470_3772_1_3021 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_935 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_498) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_498 (ec41470_3772_1_935 p r) (ec41470_3772_1_1831 p r) (ec41470_3772_1_3007 p r)

private theorem ec41470_3772_1_3022 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_498 (ec41470_3772_1_1831 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_498 (ec41470_3772_1_935 p r) (ec41470_3772_1_1831 p r) (ec41470_3772_1_3007 p r)

private theorem ec41470_3772_1_3023 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_935 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_498) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_498 (ec41470_3772_1_935 p r) (ec41470_3772_1_1831 p r) (ec41470_3772_1_3007 p r)

private theorem ec41470_3772_1_3024 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 4915199)) ec41470_3772_1_1601) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1601 Bool.false (nat_lit 4915199) (ec41470_3772_1_3014 p r)

private theorem ec41470_3772_1_3026 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 4915199)) ec41470_3772_1_1802) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1802 Bool.false (nat_lit 4915199) (ec41470_3772_1_3017 p r)

private theorem ec41470_3772_1_3027 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3772_1_652 p) (ec41470_3772_1_196 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1324 ec41470_3772_1_1105) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2656 p r (ec41470_3772_1_2841 p r)

private theorem ec41470_3772_1_3028 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1324 ec41470_3772_1_1105) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3027 p r (ec41470_3772_1_1047 p)

private theorem ec41470_3772_1_3029 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_84 p r) (ec41470_3772_1_795 p))) (Nat.add ec41470_3772_1_1223 ec41470_3772_1_1244) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2766 p r (ec41470_3772_1_2741 p r)

private theorem ec41470_3772_1_3031 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_3772_1_214 (ec41470_3772_1_595 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1114 ec41470_3772_1_1347) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2884 p r (ec41470_3772_1_2615 p r)

private theorem ec41470_3772_1_3032 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_595 p) ec41470_3772_1_233) (Nat.add ec41470_3772_1_1347 ec41470_3772_1_1115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2643 p r (ec41470_3772_1_2870 p r)

private theorem ec41470_3772_1_3033 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_69) ec41470_3772_1_1312 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3772_1_153 ec41470_3772_1_69)) (Nat.add ec41470_3772_1_1305 ec41470_3772_1_1312) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2130 p r ec41470_3772_1_153 ec41470_3772_1_69 ec41470_3772_1_1305 ec41470_3772_1_1312 (ec41470_3772_1_3019 p r)

private theorem ec41470_3772_1_3034 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3772_1_935 p r))) (Nat.mul (nat_lit 65536) ec41470_3772_1_1283) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2126 p r (ec41470_3772_1_935 p r) ec41470_3772_1_1283 (nat_lit 65536) (ec41470_3772_1_3023 p r)

private theorem ec41470_3772_1_3035 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_898 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_465) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_465 (ec41470_3772_1_898 p r) (ec41470_3772_1_1794 p) (ec41470_3772_1_3022 p r)

private theorem ec41470_3772_1_3036 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_898 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_465) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_465 (ec41470_3772_1_898 p r) (ec41470_3772_1_1794 p) (ec41470_3772_1_3022 p r)

private theorem ec41470_3772_1_3037 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_465 (ec41470_3772_1_1794 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_465 (ec41470_3772_1_898 p r) (ec41470_3772_1_1794 p) (ec41470_3772_1_3022 p r)

private theorem ec41470_3772_1_3038 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 3221225471995084799)) ec41470_3772_1_1569) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1569 Bool.false (nat_lit 3221225471995084799) (ec41470_3772_1_3028 p r)

private theorem ec41470_3772_1_3039 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1765 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1807 ec41470_3772_1_1765) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1807 ec41470_3772_1_1765 Bool.false Bool.false (ec41470_3772_1_3026 p r)

private theorem ec41470_3772_1_3040 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (ec41470_3772_1_935 p r) ec41470_3772_1_1163 → @Eq Real (ec41470_3772_1_935 p r) (ec41470_3772_1_880 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1586 ec41470_3772_1_1163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2081 p r (ec41470_3772_1_880 p r) (ec41470_3772_1_935 p r) ec41470_3772_1_1586 ec41470_3772_1_1163 (ec41470_3772_1_3029 p r)

private theorem ec41470_3772_1_3042 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_748 p) (ec41470_3772_1_415 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1279 ec41470_3772_1_1696) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2709 p r (ec41470_3772_1_2818 p r)

private theorem ec41470_3772_1_3043 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1706 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1589 ec41470_3772_1_1706) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1589 ec41470_3772_1_1706 Bool.false Bool.false (ec41470_3772_1_3038 p r)

private theorem ec41470_3772_1_3045 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_898 p r) ec41470_3772_1_233) ec41470_3772_1_1580 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3772_1_935 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_898 p r) ec41470_3772_1_233) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1289 ec41470_3772_1_1580) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2124 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3772_1_935 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_898 p r) ec41470_3772_1_233) ec41470_3772_1_1289 ec41470_3772_1_1580 (ec41470_3772_1_3034 p r)

private theorem ec41470_3772_1_3046 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) ec41470_3772_1_233 ec41470_3772_1_1189 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_898 p r) ec41470_3772_1_233) (Nat.add ec41470_3772_1_1269 ec41470_3772_1_1189) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2125 p r (ec41470_3772_1_898 p r) ec41470_3772_1_233 ec41470_3772_1_1269 ec41470_3772_1_1189 (ec41470_3772_1_3036 p r)

private theorem ec41470_3772_1_3047 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_1301 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_356) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_356 (ec41470_3772_1_1301 p) (ec41470_3772_1_1620 p) (ec41470_3772_1_3037 p r)

private theorem ec41470_3772_1_3048 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_1301 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_356) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_356 (ec41470_3772_1_1301 p) (ec41470_3772_1_1620 p) (ec41470_3772_1_3037 p r)

private theorem ec41470_3772_1_3049 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_356 (ec41470_3772_1_1620 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_356 (ec41470_3772_1_1301 p) (ec41470_3772_1_1620 p) (ec41470_3772_1_3037 p r)

private theorem ec41470_3772_1_3050 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_3772_1_659 p) (ec41470_3772_1_726 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1455 ec41470_3772_1_1591) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2086 p r (ec41470_3772_1_659 p) (ec41470_3772_1_726 p) ec41470_3772_1_1455 ec41470_3772_1_1591 (ec41470_3772_1_2089 p r (ec41470_3772_1_626 p) ec41470_3772_1_1446 (nat_lit 65536) (ec41470_3772_1_2075 p r ec41470_3772_1_1027 (ec41470_3772_1_626 p) (ec41470_3772_1_2068 p r) (ec41470_3772_1_2078 p r))) (ec41470_3772_1_3010 p r)

private theorem ec41470_3772_1_3051 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1455 ec41470_3772_1_1591) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3050 p r (ec41470_3772_1_826 p)

private theorem ec41470_3772_1_3052 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1279 ec41470_3772_1_1696) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3042 p r (ec41470_3772_1_2107 p)

private theorem ec41470_3772_1_3053 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1745 ec41470_3772_1_1670) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2619 p r (ec41470_3772_1_2922 p r)

private theorem ec41470_3772_1_3054 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 4915199999)) ec41470_3772_1_1801) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1801 Bool.true (nat_lit 4915199999) (ec41470_3772_1_3051 p r)

private theorem ec41470_3772_1_3055 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 4915199)) ec41470_3772_1_1803) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1803 Bool.false (nat_lit 4915199) (ec41470_3772_1_3052 p r)

private theorem ec41470_3772_1_3056 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_1336 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_251) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_251 (ec41470_3772_1_1336 p) (ec41470_3772_1_1136 p) (ec41470_3772_1_3049 p r)

private theorem ec41470_3772_1_3057 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_251 (ec41470_3772_1_1136 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_251 (ec41470_3772_1_1336 p) (ec41470_3772_1_1136 p) (ec41470_3772_1_3049 p r)

private theorem ec41470_3772_1_3058 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_1336 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_251) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_251 (ec41470_3772_1_1336 p) (ec41470_3772_1_1136 p) (ec41470_3772_1_3049 p r)

private theorem ec41470_3772_1_3059 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (ec41470_3772_1_1336 p) ec41470_3772_1_1249 → @Eq Real (ec41470_3772_1_1336 p) (ec41470_3772_1_1301 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1264 ec41470_3772_1_1249) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2134 p r (ec41470_3772_1_1301 p) (ec41470_3772_1_1336 p) ec41470_3772_1_1264 ec41470_3772_1_1249 (ec41470_3772_1_3048 p r)

private theorem ec41470_3772_1_3061 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1832 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1808 ec41470_3772_1_1832) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1808 ec41470_3772_1_1832 Bool.false Bool.false (ec41470_3772_1_3055 p r)

private theorem ec41470_3772_1_3062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) ec41470_3772_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_164) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_164 ec41470_3772_1_68 (ec41470_3772_1_985 p) (ec41470_3772_1_3057 p r)

private theorem ec41470_3772_1_3063 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_164 (ec41470_3772_1_985 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_164 ec41470_3772_1_68 (ec41470_3772_1_985 p) (ec41470_3772_1_3057 p r)

private theorem ec41470_3772_1_3064 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_164) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_164 ec41470_3772_1_68 (ec41470_3772_1_985 p) (ec41470_3772_1_3057 p r)

private theorem ec41470_3772_1_3065 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_72) ec41470_3772_1_1483 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_1336 p) ec41470_3772_1_72)) (Nat.add ec41470_3772_1_1241 ec41470_3772_1_1483) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2130 p r (ec41470_3772_1_1336 p) ec41470_3772_1_72 ec41470_3772_1_1241 ec41470_3772_1_1483 (ec41470_3772_1_3056 p r)

private theorem ec41470_3772_1_3067 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_587) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_86) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_86 ec41470_3772_1_587 (ec41470_3772_1_611 p) (ec41470_3772_1_3063 p r)

private theorem ec41470_3772_1_3068 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_86 (ec41470_3772_1_611 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_86 ec41470_3772_1_587 (ec41470_3772_1_611 p) (ec41470_3772_1_3063 p r)

private theorem ec41470_3772_1_3069 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) ec41470_3772_1_587 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_86) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_86 ec41470_3772_1_587 (ec41470_3772_1_611 p) (ec41470_3772_1_3063 p r)

private theorem ec41470_3772_1_3070 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_3772_1_655 p) (ec41470_3772_1_731 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1448 ec41470_3772_1_1581) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2191 p r (ec41470_3772_1_3032 p r)

private theorem ec41470_3772_1_3071 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1448 ec41470_3772_1_1581) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3070 p r (ec41470_3772_1_827 p)

private theorem ec41470_3772_1_3072 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_1108 p)) (Nat.mul (nat_lit 2) ec41470_3772_1_1333) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (Nat.add (Nat.add ec41470_3772_1_2145 ec41470_3772_1_2155) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec41470_3772_1_1333) ec41470_3772_1_1269)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (Nat.add ec41470_3772_1_2145 ec41470_3772_1_2155) s → @LE.le Real Real.instLE (ec41470_3772_1_898 p r) (ec41470_3772_1_1108 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) (Nat.add ec41470_3772_1_2145 ec41470_3772_1_2155) (ec41470_3772_1_898 p r) (ec41470_3772_1_1108 p) ec41470_3772_1_1269 (Nat.mul (nat_lit 2) ec41470_3772_1_1333) (ec41470_3772_1_3036 p r)

private theorem ec41470_3772_1_3073 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3772_1_153 ec41470_3772_1_69)) (Nat.add ec41470_3772_1_1195 ec41470_3772_1_1198) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2823 p r (ec41470_3772_1_2783 p r)

private theorem ec41470_3772_1_3075 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 52)) ec41470_3772_1_1796) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1796 Bool.true (nat_lit 52) (ec41470_3772_1_3071 p r)

private theorem ec41470_3772_1_3076 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) ec41470_3772_1_68 ec41470_3772_1_1147 → @Eq Real ec41470_3772_1_68 ec41470_3772_1_378 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1546 ec41470_3772_1_1147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2081 p r ec41470_3772_1_378 ec41470_3772_1_68 ec41470_3772_1_1546 ec41470_3772_1_1147 (ec41470_3772_1_3073 p r)

private theorem ec41470_3772_1_3077 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r) ec41470_3772_1_30 ec41470_3772_1_398 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2122 p r ec41470_3772_1_30 (ec41470_3772_1_196 p) ec41470_3772_1_398 (ec41470_3772_1_3068 p r)

private theorem ec41470_3772_1_3078 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (ec41470_3772_1_196 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 ec41470_3772_1_30) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r ec41470_3772_1_30 (ec41470_3772_1_196 p) ec41470_3772_1_398 (ec41470_3772_1_3068 p r)

private theorem ec41470_3772_1_3079 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_196 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 ec41470_3772_1_30) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r ec41470_3772_1_30 (ec41470_3772_1_196 p) ec41470_3772_1_398 (ec41470_3772_1_3068 p r)

private theorem ec41470_3772_1_3080 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_3772_1_587)) (Nat.mul (nat_lit 100) ec41470_3772_1_1205) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2136 p r (nat_lit 100) (ec41470_3772_1_3067 p r)

private theorem ec41470_3772_1_3081 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 719) ec41470_3772_1_587) (Nat.mul (nat_lit 719) ec41470_3772_1_1209) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2129 p r ec41470_3772_1_587 ec41470_3772_1_1209 (nat_lit 719) (ec41470_3772_1_3069 p r)

private theorem ec41470_3772_1_3082 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_3772_1_587)) (Nat.mul (nat_lit 594) ec41470_3772_1_1205) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2136 p r (nat_lit 594) (ec41470_3772_1_3067 p r)

private theorem ec41470_3772_1_3085 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2077 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_1113 p) ec41470_3772_1_612) (Nat.add ec41470_3772_1_1213 ec41470_3772_1_1143) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2784 p r (ec41470_3772_1_2844 p r)

private theorem ec41470_3772_1_3086 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1806 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1798 ec41470_3772_1_1806) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1798 ec41470_3772_1_1806 Bool.true Bool.true (ec41470_3772_1_3075 p r)

private theorem ec41470_3772_1_3087 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1714 ec41470_3772_1_1699) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2785 p r (ec41470_3772_1_2850 p r)

private theorem ec41470_3772_1_3088 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) ec41470_3772_1_128 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_1162 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2121 p r (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 121694457621724331548137836746446726453840)) (ec41470_3772_1_3077 p r)

private theorem ec41470_3772_1_3089 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_1162 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2119 p r (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 121694457621724331548137836746446726453840)) (ec41470_3772_1_3077 p r)

private theorem ec41470_3772_1_3090 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_196 p))) ec41470_3772_1_1182 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2131 p r (ec41470_3772_1_196 p) ec41470_3772_1_1182 (ec41470_3772_1_3078 p r)

private theorem ec41470_3772_1_3091 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec41470_3772_1_196 p))) (Nat.mul (nat_lit 10000) ec41470_3772_1_1191) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2126 p r (ec41470_3772_1_196 p) ec41470_3772_1_1191 (nat_lit 10000) (ec41470_3772_1_3079 p r)

private theorem ec41470_3772_1_3092 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_67 p) (ec41470_3772_1_583 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1417 ec41470_3772_1_1438) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2852 p r (ec41470_3772_1_2779 p r)

private theorem ec41470_3772_1_3093 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1417 ec41470_3772_1_1438) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3092 p r (ec41470_3772_1_661 p)

private theorem ec41470_3772_1_3094 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) ec41470_3772_1_208 ec41470_3772_1_1186 → @LT.lt Real Real.instLT ec41470_3772_1_606 ec41470_3772_1_208 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1227 ec41470_3772_1_1186) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2124 p r ec41470_3772_1_606 ec41470_3772_1_208 ec41470_3772_1_1227 ec41470_3772_1_1186 (ec41470_3772_1_3080 p r)

private theorem ec41470_3772_1_3095 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) ec41470_3772_1_129 ec41470_3772_1_1328 → @LE.le Real Real.instLE ec41470_3772_1_615 ec41470_3772_1_129 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1230 ec41470_3772_1_1328) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2128 p r ec41470_3772_1_615 ec41470_3772_1_129 ec41470_3772_1_1230 ec41470_3772_1_1328 (ec41470_3772_1_3082 p r)

private theorem ec41470_3772_1_3096 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3772_1_73 ec41470_3772_1_587 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1176 ec41470_3772_1_1125) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2811 p r (ec41470_3772_1_2830 p r)

private theorem ec41470_3772_1_3097 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1176 ec41470_3772_1_1125) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3096 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec41470_3772_1_3098 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1855 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1864 ec41470_3772_1_1855) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1864 ec41470_3772_1_1855 Bool.false Bool.false (ec41470_3772_1_3087 p r)

private theorem ec41470_3772_1_3099 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec41470_3772_1_615 ec41470_3772_1_129 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1146 ec41470_3772_1_1211) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2860 p r (ec41470_3772_1_2794 p r)

private theorem ec41470_3772_1_3100 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1146 ec41470_3772_1_1211) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3099 p r ec41470_3772_1_421

private theorem ec41470_3772_1_3101 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 14745599)) ec41470_3772_1_1524) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1524 Bool.false (nat_lit 14745599) (ec41470_3772_1_3097 p r)

private theorem ec41470_3772_1_3102 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec41470_3772_1_128) (Nat.mul (nat_lit 70) ec41470_3772_1_1175) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2135 p r (nat_lit 70) (ec41470_3772_1_3088 p r)

private theorem ec41470_3772_1_3103 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec41470_3772_1_128)) (Nat.mul (nat_lit 18446744073709551616) ec41470_3772_1_1179) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2126 p r ec41470_3772_1_128 ec41470_3772_1_1179 (nat_lit 18446744073709551616) (ec41470_3772_1_3089 p r)

private theorem ec41470_3772_1_3104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_3772_1_128) (Nat.mul (nat_lit 1048576) ec41470_3772_1_1175) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2135 p r (nat_lit 1048576) (ec41470_3772_1_3088 p r)

private theorem ec41470_3772_1_3105 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (ec41470_3772_1_320 p) ec41470_3772_1_1475 → @Eq Real (ec41470_3772_1_320 p) (ec41470_3772_1_219 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1182 ec41470_3772_1_1475) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2134 p r (ec41470_3772_1_219 p) (ec41470_3772_1_320 p) ec41470_3772_1_1182 ec41470_3772_1_1475 (ec41470_3772_1_3090 p r)

private theorem ec41470_3772_1_3106 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (ec41470_3772_1_626 p) ec41470_3772_1_1519 → @Eq Real (ec41470_3772_1_626 p) (ec41470_3772_1_287 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1204 ec41470_3772_1_1519) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2134 p r (ec41470_3772_1_287 p) (ec41470_3772_1_626 p) ec41470_3772_1_1204 ec41470_3772_1_1519 (ec41470_3772_1_3091 p r)

private theorem ec41470_3772_1_3107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 2516582399)) ec41470_3772_1_1744) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1744 Bool.false (nat_lit 2516582399) (ec41470_3772_1_3093 p r)

private theorem ec41470_3772_1_3108 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_917 p) (ec41470_3772_1_861 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1768 ec41470_3772_1_1461) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2950 p r (ec41470_3772_1_2691 p r)

private theorem ec41470_3772_1_3109 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 19199)) ec41470_3772_1_1538) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1538 Bool.false (nat_lit 19199) (ec41470_3772_1_3100 p r)

private theorem ec41470_3772_1_3110 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1619 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1529 ec41470_3772_1_1619) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1529 ec41470_3772_1_1619 Bool.false Bool.false (ec41470_3772_1_3101 p r)

private theorem ec41470_3772_1_3111 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_128 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add (nat_lit 0) ec41470_3772_1_1175) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2124 p r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_128 (nat_lit 0) ec41470_3772_1_1175 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3772_1_2123 p r)) (ec41470_3772_1_3088 p r)

private theorem ec41470_3772_1_3112 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add (nat_lit 0) ec41470_3772_1_1175) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3111 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec41470_3772_1_3113 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1768 ec41470_3772_1_1461) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3108 p r (ec41470_3772_1_2099 p)

private theorem ec41470_3772_1_3114 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (ec41470_3772_1_595 p) ec41470_3772_1_1395 → @LT.lt Real Real.instLT ec41470_3772_1_214 (ec41470_3772_1_595 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1197 ec41470_3772_1_1395) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2124 p r ec41470_3772_1_214 (ec41470_3772_1_595 p) ec41470_3772_1_1197 ec41470_3772_1_1395 (ec41470_3772_1_3103 p r)

private theorem ec41470_3772_1_3115 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1705 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1544 ec41470_3772_1_1705) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1544 ec41470_3772_1_1705 Bool.false Bool.true (ec41470_3772_1_3109 p r)

private theorem ec41470_3772_1_3116 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_583 p) (ec41470_3772_1_147 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1436 ec41470_3772_1_1419) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2848 p r (ec41470_3772_1_2833 p r)

private theorem ec41470_3772_1_3117 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1436 ec41470_3772_1_1419) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3116 p r (ec41470_3772_1_481 p)

private theorem ec41470_3772_1_3118 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 30423614405431082882083853099332200804913)) ec41470_3772_1_1187) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1187 Bool.true (nat_lit 30423614405431082882083853099332200804913) (ec41470_3772_1_3112 p r)

private theorem ec41470_3772_1_3119 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 2516582399)) ec41470_3772_1_1846) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1846 Bool.false (nat_lit 2516582399) (ec41470_3772_1_3113 p r)

private theorem ec41470_3772_1_3120 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_1306 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_898 p r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1497 ec41470_3772_1_1273) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2479 p r (ec41470_3772_1_3035 p r)

private theorem ec41470_3772_1_3121 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1497 ec41470_3772_1_1273) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3120 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule_q842 (ec41470_3772_1_993 p r))

private theorem ec41470_3772_1_3123 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 2516582399)) ec41470_3772_1_1743) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1743 Bool.false (nat_lit 2516582399) (ec41470_3772_1_3117 p r)

private theorem ec41470_3772_1_3124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_626 p) (ec41470_3772_1_287 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1204 ec41470_3772_1_1519) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3106 p r (ec41470_3772_1_2121 p r ec41470_3772_1_1151 (ec41470_3772_1_626 p) (ec41470_3772_1_2116 p r) (ec41470_3772_1_2120 p r))

private theorem ec41470_3772_1_3125 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1204 ec41470_3772_1_1519) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3124 p r (ec41470_3772_1_525 p)

private theorem ec41470_3772_1_3126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3772_1_654 p) (ec41470_3772_1_78 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1404 ec41470_3772_1_1428) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2910 p r (ec41470_3772_1_2808 p r)

private theorem ec41470_3772_1_3127 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1404 ec41470_3772_1_1428) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3126 p r (ec41470_3772_1_1015 p)

private theorem ec41470_3772_1_3129 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 76799)) ec41470_3772_1_1721) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1721 Bool.false (nat_lit 76799) (ec41470_3772_1_3121 p r)

private theorem ec41470_3772_1_3130 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1784 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1754 ec41470_3772_1_1784) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1754 ec41470_3772_1_1784 Bool.false Bool.false (ec41470_3772_1_3123 p r)

private theorem ec41470_3772_1_3131 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_3772_1_606 ec41470_3772_1_208 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1142 ec41470_3772_1_1107) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2859 p r (ec41470_3772_1_2869 p r)

private theorem ec41470_3772_1_3132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1142 ec41470_3772_1_1107) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3131 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

private theorem ec41470_3772_1_3134 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 164926744166399999)) ec41470_3772_1_1717) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1717 Bool.false (nat_lit 164926744166399999) (ec41470_3772_1_3125 p r)

private theorem ec41470_3772_1_3135 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_180 p) ec41470_3772_1_77) (Nat.add ec41470_3772_1_1447 ec41470_3772_1_1369) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2774 p r (ec41470_3772_1_2946 p r)

private theorem ec41470_3772_1_3136 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 2516582399999)) ec41470_3772_1_1738) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1738 Bool.false (nat_lit 2516582399999) (ec41470_3772_1_3127 p r)

private theorem ec41470_3772_1_3137 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 82559)) ec41470_3772_1_1500) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1500 Bool.true (nat_lit 82559) (ec41470_3772_1_3132 p r)

private theorem ec41470_3772_1_3138 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1781 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1736 ec41470_3772_1_1781) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1736 ec41470_3772_1_1781 Bool.false Bool.false (ec41470_3772_1_3129 p r)

private theorem ec41470_3772_1_3139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3772_1_917 p) (ec41470_3772_1_84 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1463 ec41470_3772_1_1345) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2718 p r (ec41470_3772_1_2972 p r)

private theorem ec41470_3772_1_3140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1463 ec41470_3772_1_1345) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3139 p r (ec41470_3772_1_2100 p r)

private theorem ec41470_3772_1_3141 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_654 p) (ec41470_3772_1_593 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1412 ec41470_3772_1_1403) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2881 p r (ec41470_3772_1_2890 p r)

private theorem ec41470_3772_1_3142 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1412 ec41470_3772_1_1403) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3141 p r (ec41470_3772_1_621 p)

private theorem ec41470_3772_1_3143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1114 ec41470_3772_1_1347) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3031 p r (ec41470_3772_1_2628 p)

private theorem ec41470_3772_1_3145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 2516582399)) ec41470_3772_1_1722) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1722 Bool.false (nat_lit 2516582399) (ec41470_3772_1_3140 p r)

private theorem ec41470_3772_1_3146 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec41470_3772_1_126 ec41470_3772_1_604 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1512 ec41470_3772_1_1229) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2429 p r (ec41470_3772_1_3081 p r)

private theorem ec41470_3772_1_3147 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1512 ec41470_3772_1_1229) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3146 p r ec41470_3772_1_423

private theorem ec41470_3772_1_3148 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 2516582399999)) ec41470_3772_1_1720) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1720 Bool.false (nat_lit 2516582399999) (ec41470_3772_1_3142 p r)

private theorem ec41470_3772_1_3149 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 3221225471995084746)) ec41470_3772_1_1587) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1587 Bool.true (nat_lit 3221225471995084746) (ec41470_3772_1_3143 p r)

private theorem ec41470_3772_1_3151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 299)) ec41470_3772_1_1718) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1718 Bool.false (nat_lit 299) (ec41470_3772_1_3147 p r)

private theorem ec41470_3772_1_3152 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1684 ec41470_3772_1_1698) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2938 p r (ec41470_3772_1_2861 p r)

private theorem ec41470_3772_1_3153 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1726 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1590 ec41470_3772_1_1726) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1590 ec41470_3772_1_1726 Bool.true Bool.false (ec41470_3772_1_3149 p r)

private theorem ec41470_3772_1_3154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_1336 p) ec41470_3772_1_72)) (Nat.add ec41470_3772_1_1241 ec41470_3772_1_1483) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3065 p r (ec41470_3772_1_2559 p r)

private theorem ec41470_3772_1_3156 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (ec41470_3772_1_1473 p) ec41470_3772_1_1454 → @Eq Real (ec41470_3772_1_1473 p) (ec41470_3772_1_1361 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1712 ec41470_3772_1_1454) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2134 p r (ec41470_3772_1_1361 p) (ec41470_3772_1_1473 p) ec41470_3772_1_1712 ec41470_3772_1_1454 (ec41470_3772_1_3154 p r)

private theorem ec41470_3772_1_3157 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_1113 p) (ec41470_3772_1_916 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1201 ec41470_3772_1_1611) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2786 p r (ec41470_3772_1_2995 p r)

private theorem ec41470_3772_1_3158 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_652 p) (ec41470_3772_1_595 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1392 ec41470_3772_1_1384) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2930 p r (ec41470_3772_1_2932 p r)

private theorem ec41470_3772_1_3159 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1392 ec41470_3772_1_1384) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3158 p r (ec41470_3772_1_620 p)

private theorem ec41470_3772_1_3160 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1201 ec41470_3772_1_1611) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3157 p r (ec41470_3772_1_2148 p)

private theorem ec41470_3772_1_3161 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 1649267441661483417599)) ec41470_3772_1_1711) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1711 Bool.false (nat_lit 1649267441661483417599) (ec41470_3772_1_3159 p r)

private theorem ec41470_3772_1_3162 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 4915199)) ec41470_3772_1_1762) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1762 Bool.false (nat_lit 4915199) (ec41470_3772_1_3160 p r)

private theorem ec41470_3772_1_3164 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1733 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1716 ec41470_3772_1_1733) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1716 ec41470_3772_1_1733 Bool.false Bool.false (ec41470_3772_1_3161 p r)

private theorem ec41470_3772_1_3165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_320 p) (ec41470_3772_1_219 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1182 ec41470_3772_1_1475) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3105 p r (ec41470_3772_1_2621 p r)

private theorem ec41470_3772_1_3166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1182 ec41470_3772_1_1475) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3165 p r (ec41470_3772_1_200 p)

private theorem ec41470_3772_1_3168 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 2516582399)) ec41470_3772_1_1704) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1704 Bool.false (nat_lit 2516582399) (ec41470_3772_1_3166 p r)

private theorem ec41470_3772_1_3169 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1808 ec41470_3772_1_1832) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3061 p r (ec41470_3772_1_2738 p r)

private theorem ec41470_3772_1_3170 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_935 p r) (ec41470_3772_1_880 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1586 ec41470_3772_1_1163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3040 p r (ec41470_3772_1_2805 p r)

private theorem ec41470_3772_1_3171 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1602 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1707 ec41470_3772_1_1602) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1707 ec41470_3772_1_1602 Bool.false Bool.false (ec41470_3772_1_3168 p r)

private theorem ec41470_3772_1_3172 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1915 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1933 ec41470_3772_1_1915) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1933 ec41470_3772_1_1915 Bool.false Bool.false (ec41470_3772_1_3169 p r)

private theorem ec41470_3772_1_3173 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1589 ec41470_3772_1_1706) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3043 p r (ec41470_3772_1_2826 p r)

private theorem ec41470_3772_1_3174 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1713 ec41470_3772_1_1865) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2817 p r (ec41470_3772_1_3053 p r)

private theorem ec41470_3772_1_3175 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1586 ec41470_3772_1_1163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3170 p r (ec41470_3772_1_2158 p r)

private theorem ec41470_3772_1_3176 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1924 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1844 ec41470_3772_1_1924) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1844 ec41470_3772_1_1924 Bool.false Bool.true (ec41470_3772_1_3173 p r)

private theorem ec41470_3772_1_3177 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_67 p) ec41470_3772_1_68)) (Nat.add ec41470_3772_1_1439 ec41470_3772_1_1225) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2802 p r (ec41470_3772_1_3064 p r)

private theorem ec41470_3772_1_3178 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 4915199)) ec41470_3772_1_1748) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1748 Bool.false (nat_lit 4915199) (ec41470_3772_1_3175 p r)

private theorem ec41470_3772_1_3179 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1954 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1932 ec41470_3772_1_1954) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1932 ec41470_3772_1_1954 Bool.false Bool.false (ec41470_3772_1_3174 p r)

private theorem ec41470_3772_1_3180 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (ec41470_3772_1_716 p) ec41470_3772_1_1470 → @Eq Real (ec41470_3772_1_716 p) (ec41470_3772_1_293 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1689 ec41470_3772_1_1470) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2134 p r (ec41470_3772_1_293 p) (ec41470_3772_1_716 p) ec41470_3772_1_1689 ec41470_3772_1_1470 (ec41470_3772_1_3177 p r)

private theorem ec41470_3772_1_3182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_795 p) (ec41470_3772_1_769 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1356 ec41470_3772_1_1352) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2970 p r (ec41470_3772_1_2966 p r)

private theorem ec41470_3772_1_3183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1356 ec41470_3772_1_1352) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3182 p r (ec41470_3772_1_768 p)

private theorem ec41470_3772_1_3185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 2516582399)) ec41470_3772_1_1693) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1693 Bool.false (nat_lit 2516582399) (ec41470_3772_1_3183 p r)

private theorem ec41470_3772_1_3186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3772_1_68 ec41470_3772_1_378 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1546 ec41470_3772_1_1147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3076 p r (ec41470_3772_1_2820 p r)

private theorem ec41470_3772_1_3187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1546 ec41470_3772_1_1147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3186 p r ec41470_3772_1_414

private theorem ec41470_3772_1_3188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_84 p r) (ec41470_3772_1_795 p))) (Nat.add ec41470_3772_1_1346 ec41470_3772_1_1350) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2986 p r (ec41470_3772_1_2964 p r)

private theorem ec41470_3772_1_3189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3772_1_935 p r) (ec41470_3772_1_1293 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1164 ec41470_3772_1_1540) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2824 p r (ec41470_3772_1_3085 p r)

private theorem ec41470_3772_1_3190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.mul (Nat.succ (nat_lit 4915199)) ec41470_3772_1_1723) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2080 p r ec41470_3772_1_1723 Bool.false (nat_lit 4915199) (ec41470_3772_1_3187 p r)

private theorem ec41470_3772_1_3191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1690 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1697 ec41470_3772_1_1690) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1697 ec41470_3772_1_1690 Bool.false Bool.false (ec41470_3772_1_3185 p r)

private theorem ec41470_3772_1_3192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (ec41470_3772_1_935 p r) ec41470_3772_1_1278 → @Eq Real (ec41470_3772_1_935 p r) (ec41470_3772_1_880 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1686 ec41470_3772_1_1278) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2134 p r (ec41470_3772_1_880 p r) (ec41470_3772_1_935 p r) ec41470_3772_1_1686 ec41470_3772_1_1278 (ec41470_3772_1_3188 p r)

private theorem ec41470_3772_1_3195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3772_1_77 ec41470_3772_1_130 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1374 ec41470_3772_1_1309) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2954 p r (ec41470_3772_1_3018 p r)

private theorem ec41470_3772_1_3196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1374 ec41470_3772_1_1309) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3195 p r ec41470_3772_1_229

private theorem ec41470_3772_1_3198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 2516582399)) ec41470_3772_1_1685) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1685 Bool.false (nat_lit 2516582399) (ec41470_3772_1_3196 p r)

private theorem ec41470_3772_1_3199 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1754 ec41470_3772_1_1784) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3130 p r (ec41470_3772_1_2775 p r)

private theorem ec41470_3772_1_3200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_593 p) ec41470_3772_1_233) (Nat.add ec41470_3772_1_1407 ec41470_3772_1_1189) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2879 p r (ec41470_3772_1_3104 p r)

private theorem ec41470_3772_1_3201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_1473 p) (ec41470_3772_1_1361 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1712 ec41470_3772_1_1454) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3156 p r (ec41470_3772_1_2728 p r)

private theorem ec41470_3772_1_3202 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1712 ec41470_3772_1_1454) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3201 p r (ec41470_3772_1_1880 p)

private theorem ec41470_3772_1_3203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1647 ec41470_3772_1_1614) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2993 p r (ec41470_3772_1_3024 p r)

private theorem ec41470_3772_1_3204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3772_1_652 p) (ec41470_3772_1_196 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1383 ec41470_3772_1_1182) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2943 p r (ec41470_3772_1_3078 p r)

private theorem ec41470_3772_1_3205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1383 ec41470_3772_1_1182) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3204 p r (ec41470_3772_1_1047 p)

private theorem ec41470_3772_1_3206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 76799)) ec41470_3772_1_1826) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1826 Bool.false (nat_lit 76799) (ec41470_3772_1_3202 p r)

private theorem ec41470_3772_1_3207 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_595 p) ec41470_3772_1_233) (Nat.add ec41470_3772_1_1395 ec41470_3772_1_1189) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2928 p r (ec41470_3772_1_3104 p r)

private theorem ec41470_3772_1_3208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_3772_1_214 (ec41470_3772_1_595 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1197 ec41470_3772_1_1395) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3114 p r (ec41470_3772_1_2912 p r)

private theorem ec41470_3772_1_3209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3772_1_153 ec41470_3772_1_69)) (Nat.add ec41470_3772_1_1305 ec41470_3772_1_1312) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3033 p r (ec41470_3772_1_2999 p r)

private theorem ec41470_3772_1_3210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 1649267441661483417599)) ec41470_3772_1_1640) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1640 Bool.false (nat_lit 1649267441661483417599) (ec41470_3772_1_3205 p r)

private theorem ec41470_3772_1_3211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1771 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1828 ec41470_3772_1_1771) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1828 ec41470_3772_1_1771 Bool.false Bool.true (ec41470_3772_1_3206 p r)

private theorem ec41470_3772_1_3212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) ec41470_3772_1_68 ec41470_3772_1_1224 → @Eq Real ec41470_3772_1_68 ec41470_3772_1_378 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1655 ec41470_3772_1_1224) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2134 p r ec41470_3772_1_378 ec41470_3772_1_68 ec41470_3772_1_1655 ec41470_3772_1_1224 (ec41470_3772_1_3209 p r)

private theorem ec41470_3772_1_3213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1783 ec41470_3772_1_1724) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2814 p r (ec41470_3772_1_3151 p r)

private theorem ec41470_3772_1_3214 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1740 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1653 ec41470_3772_1_1740) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1653 ec41470_3772_1_1740 Bool.false Bool.false (ec41470_3772_1_3210 p r)

private theorem ec41470_3772_1_3215 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_3772_1_659 p) (ec41470_3772_1_726 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1528 ec41470_3772_1_1659) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2228 p r (ec41470_3772_1_3200 p r)

private theorem ec41470_3772_1_3216 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1528 ec41470_3772_1_1659) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3215 p r (ec41470_3772_1_826 p)

private theorem ec41470_3772_1_3217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_1301 p) (ec41470_3772_1_1103 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1326 ec41470_3772_1_1263) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3004 p r (ec41470_3772_1_3047 p r)

private theorem ec41470_3772_1_3218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1326 ec41470_3772_1_1263) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3217 p r (ec41470_3772_1_1101 p)

private theorem ec41470_3772_1_3219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1138 ec41470_3772_1_1507) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2909 p r (ec41470_3772_1_3137 p r)

private theorem ec41470_3772_1_3220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 2516582399999)) ec41470_3772_1_1823) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1823 Bool.true (nat_lit 2516582399999) (ec41470_3772_1_3216 p r)

private theorem ec41470_3772_1_3221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 76799)) ec41470_3772_1_1638) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1638 Bool.false (nat_lit 76799) (ec41470_3772_1_3218 p r)

private theorem ec41470_3772_1_3222 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1775 ec41470_3772_1_1727) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2925 p r (ec41470_3772_1_3134 p r)

private theorem ec41470_3772_1_3223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (Nat.add (Nat.add ec41470_3772_1_2145 ec41470_3772_1_2155) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec41470_3772_1_1333) ec41470_3772_1_1269)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (Nat.add ec41470_3772_1_2145 ec41470_3772_1_2155) s → @LE.le Real Real.instLE (ec41470_3772_1_898 p r) (ec41470_3772_1_1108 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3072 p r (ec41470_3772_1_2997 p r)

private theorem ec41470_3772_1_3224 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (Nat.add (Nat.add ec41470_3772_1_2145 ec41470_3772_1_2155) (Nat.mul (Nat.succ (nat_lit 38399)) (Nat.add (Nat.mul (nat_lit 2) ec41470_3772_1_1333) ec41470_3772_1_1269)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (Nat.add ec41470_3772_1_2145 ec41470_3772_1_2155) s → @LE.le Real Real.instLE (ec41470_3772_1_898 p r) (ec41470_3772_1_1108 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3223 p r (nat_lit 38399)

private theorem ec41470_3772_1_3225 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (Nat.add ec41470_3772_1_2145 ec41470_3772_1_2155) s → @LE.le Real Real.instLE (ec41470_3772_1_898 p r) (ec41470_3772_1_1108 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3224 p r ((by decide +kernel))

private theorem ec41470_3772_1_3226 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 121694457621724331548137836746446726453840) ec41470_3772_1_1162 (ec41470_3772_1_2117 p r)) (Nat.add ec41470_3772_1_2145 ec41470_3772_1_2155) Bool.true → @LE.le Real Real.instLE (ec41470_3772_1_898 p r) (ec41470_3772_1_1108 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3225 p r Bool.true

private theorem ec41470_3772_1_3227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1617 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1645 ec41470_3772_1_1617) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1645 ec41470_3772_1_1617 Bool.false Bool.false (ec41470_3772_1_3221 p r)

private theorem ec41470_3772_1_3228 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1845 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1897 ec41470_3772_1_1845) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1897 ec41470_3772_1_1845 Bool.false Bool.false (ec41470_3772_1_3222 p r)

private theorem ec41470_3772_1_3229 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_716 p) (ec41470_3772_1_293 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1689 ec41470_3772_1_1470) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3180 p r (ec41470_3772_1_2663 p r)

private theorem ec41470_3772_1_3230 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1689 ec41470_3772_1_1470) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3229 p r (ec41470_3772_1_1673 p)

private theorem ec41470_3772_1_3231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 2516582399)) ec41470_3772_1_1816) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1816 Bool.false (nat_lit 2516582399) (ec41470_3772_1_3230 p r)

private theorem ec41470_3772_1_3232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3772_1_73 ec41470_3772_1_587 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1290 ec41470_3772_1_1209) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3020 p r (ec41470_3772_1_3069 p r)

private theorem ec41470_3772_1_3233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1290 ec41470_3772_1_1209) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3232 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec41470_3772_1_3234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_3772_1_655 p) (ec41470_3772_1_731 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1521 ec41470_3772_1_1649) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2316 p r (ec41470_3772_1_3207 p r)

private theorem ec41470_3772_1_3235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1521 ec41470_3772_1_1649) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3234 p r (ec41470_3772_1_827 p)

private theorem ec41470_3772_1_3236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec41470_3772_1_615 ec41470_3772_1_129 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1230 ec41470_3772_1_1328) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3095 p r (ec41470_3772_1_3005 p r)

private theorem ec41470_3772_1_3237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1230 ec41470_3772_1_1328) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3236 p r ec41470_3772_1_421

private theorem ec41470_3772_1_3238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1732 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1822 ec41470_3772_1_1732) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1822 ec41470_3772_1_1732 Bool.false Bool.false (ec41470_3772_1_3231 p r)

private theorem ec41470_3772_1_3239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 7549747199)) ec41470_3772_1_1599) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1599 Bool.false (nat_lit 7549747199) (ec41470_3772_1_3233 p r)

private theorem ec41470_3772_1_3241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 127)) ec41470_3772_1_1815) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1815 Bool.true (nat_lit 127) (ec41470_3772_1_3235 p r)

private theorem ec41470_3772_1_3242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_748 p) (ec41470_3772_1_415 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1357 ec41470_3772_1_1728) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2963 p r (ec41470_3772_1_3135 p r)

private theorem ec41470_3772_1_3243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_1336 p) (ec41470_3772_1_1301 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1264 ec41470_3772_1_1249) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3059 p r (ec41470_3772_1_3058 p r)

private theorem ec41470_3772_1_3244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1264 ec41470_3772_1_1249) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3243 p r (ec41470_3772_1_1322 p)

private theorem ec41470_3772_1_3245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 9830399)) ec41470_3772_1_1621) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1621 Bool.false (nat_lit 9830399) (ec41470_3772_1_3237 p r)

private theorem ec41470_3772_1_3246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1357 ec41470_3772_1_1728) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3242 p r (ec41470_3772_1_2107 p)

private theorem ec41470_3772_1_3249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1824 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1820 ec41470_3772_1_1824) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1820 ec41470_3772_1_1824 Bool.true Bool.true (ec41470_3772_1_3241 p r)

private theorem ec41470_3772_1_3250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 76799)) ec41470_3772_1_1593) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1593 Bool.false (nat_lit 76799) (ec41470_3772_1_3244 p r)

private theorem ec41470_3772_1_3252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1529 ec41470_3772_1_1619) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3110 p r (ec41470_3772_1_3009 p r)

private theorem ec41470_3772_1_3253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1215 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1634 ec41470_3772_1_1215) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1634 ec41470_3772_1_1215 Bool.false Bool.true (ec41470_3772_1_3245 p r)

private theorem ec41470_3772_1_3254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 2516582399)) ec41470_3772_1_1814) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1814 Bool.false (nat_lit 2516582399) (ec41470_3772_1_3246 p r)

private theorem ec41470_3772_1_3257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1848 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1821 ec41470_3772_1_1848) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1821 ec41470_3772_1_1848 Bool.false Bool.false (ec41470_3772_1_3254 p r)

private theorem ec41470_3772_1_3258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1798 ec41470_3772_1_1806) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3086 p r (ec41470_3772_1_3054 p r)

private theorem ec41470_3772_1_3259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2123 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_898 p r) ec41470_3772_1_233) (Nat.add ec41470_3772_1_1269 ec41470_3772_1_1189) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3046 p r (ec41470_3772_1_3104 p r)

private theorem ec41470_3772_1_3260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1197 ec41470_3772_1_1395) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3208 p r (ec41470_3772_1_2628 p)

private theorem ec41470_3772_1_3261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 1649267441661483417471)) ec41470_3772_1_1652) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1652 Bool.true (nat_lit 1649267441661483417471) (ec41470_3772_1_3260 p r)

private theorem ec41470_3772_1_3262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_3772_1_606 ec41470_3772_1_208 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1227 ec41470_3772_1_1186) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3094 p r (ec41470_3772_1_3102 p r)

private theorem ec41470_3772_1_3263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1227 ec41470_3772_1_1186) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3262 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

private theorem ec41470_3772_1_3264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 17107052)) ec41470_3772_1_1550) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1550 Bool.true (nat_lit 17107052) (ec41470_3772_1_3263 p r)

private theorem ec41470_3772_1_3265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1683 ec41470_3772_1_1756) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2931 p r (ec41470_3772_1_3178 p r)

private theorem ec41470_3772_1_3266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1753 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1565 ec41470_3772_1_1753) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1565 ec41470_3772_1_1753 Bool.true Bool.false (ec41470_3772_1_3264 p r)

private theorem ec41470_3772_1_3267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1850 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1868 ec41470_3772_1_1850) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1868 ec41470_3772_1_1850 Bool.false Bool.true (ec41470_3772_1_3265 p r)

private theorem ec41470_3772_1_3268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1807 ec41470_3772_1_1765) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3039 p r (ec41470_3772_1_3162 p r)

private theorem ec41470_3772_1_3269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1654 ec41470_3772_1_1735) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2953 p r (ec41470_3772_1_3190 p r)

private theorem ec41470_3772_1_3270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1813 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1859 ec41470_3772_1_1813) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1859 ec41470_3772_1_1813 Bool.false Bool.false (ec41470_3772_1_3269 p r)

private theorem ec41470_3772_1_3271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1864 ec41470_3772_1_1855) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3098 p r (ec41470_3772_1_3152 p r)

private theorem ec41470_3772_1_3274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_935 p r) (ec41470_3772_1_880 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1686 ec41470_3772_1_1278) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3192 p r (ec41470_3772_1_3021 p r)

private theorem ec41470_3772_1_3275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1686 ec41470_3772_1_1278) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3274 p r (ec41470_3772_1_2158 p r)

private theorem ec41470_3772_1_3276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 2516582399)) ec41470_3772_1_1797) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1797 Bool.false (nat_lit 2516582399) (ec41470_3772_1_3275 p r)

private theorem ec41470_3772_1_3277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1639 ec41470_3772_1_1836) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3001 p r (ec41470_3772_1_3203 p r)

private theorem ec41470_3772_1_3278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1873 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1800 ec41470_3772_1_1873) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1800 ec41470_3772_1_1873 Bool.false Bool.true (ec41470_3772_1_3276 p r)

private theorem ec41470_3772_1_3279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_2005 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1914 ec41470_3772_1_2005) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1914 ec41470_3772_1_2005 Bool.false Bool.true (ec41470_3772_1_3277 p r)

private theorem ec41470_3772_1_3280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1716 ec41470_3772_1_1733) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3164 p r (ec41470_3772_1_3148 p r)

private theorem ec41470_3772_1_3281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1909 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1872 ec41470_3772_1_1909) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1872 ec41470_3772_1_1909 Bool.false Bool.false (ec41470_3772_1_3280 p r)

private theorem ec41470_3772_1_3282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3772_1_68 ec41470_3772_1_378 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1655 ec41470_3772_1_1224) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3212 p r (ec41470_3772_1_3062 p r)

private theorem ec41470_3772_1_3283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1655 ec41470_3772_1_1224) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3282 p r ec41470_3772_1_414

private theorem ec41470_3772_1_3284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 2516582399)) ec41470_3772_1_1776) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1776 Bool.false (nat_lit 2516582399) (ec41470_3772_1_3283 p r)

private theorem ec41470_3772_1_3285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1544 ec41470_3772_1_1705) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3115 p r (ec41470_3772_1_3219 p r)

private theorem ec41470_3772_1_3286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1980 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1839 ec41470_3772_1_1980) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_1839 ec41470_3772_1_1980 Bool.true Bool.false (ec41470_3772_1_3285 p r)

private theorem ec41470_3772_1_3287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1653 ec41470_3772_1_1740) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3214 p r (ec41470_3772_1_3136 p r)

private theorem ec41470_3772_1_3288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3772_1_935 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_898 p r) ec41470_3772_1_233) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1289 ec41470_3772_1_1580) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3045 p r (ec41470_3772_1_3259 p r)

private theorem ec41470_3772_1_3289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1939 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1862 ec41470_3772_1_1939) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1862 ec41470_3772_1_1939 Bool.false Bool.true (ec41470_3772_1_3287 p r)

private theorem ec41470_3772_1_3290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1289 ec41470_3772_1_1580) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3288 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_3772_1_898 p r)).2.1 ((ec41470_3772_1_860 p r).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_888 p) (ec41470_3772_1_8 p r) ((ec41470_3772_1_851 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 44) ec41470_3772_1_106 (ec41470_3772_1_853 p) ec41470_3772_1_770 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_681 p) (nat_lit 0) ec41470_3772_1_181 (ec41470_3772_1_957 p) (ec41470_3772_1_1725 p) (nat_lit 0) ((by decide +kernel)) Bool.false (ec41470_3772_1_1274 p Bool.false Bool.false (ec41470_3772_1_1090 p Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3772_1_948 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.H p) (nat_lit 0) ec41470_3772_1_257 (ec41470_3772_1_954 p) (ec41470_3772_1_1517 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_558 p) (OAI.NumberTheory.ABC.Effective.Params.H p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3772_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 500))).1 (ec41470_3772_1_658 p)))) (ec41470_3772_1_1928 p))) ((ec41470_3772_1_201 p).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.k p)).1)) (ec41470_3772_1_111 p r)) ((ec41470_3772_1_767 p).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 68) ec41470_3772_1_80 (ec41470_3772_1_937 p) ec41470_3772_1_740 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_734 p) (nat_lit 0) ec41470_3772_1_302 (ec41470_3772_1_1016 p) (ec41470_3772_1_1563 p) (nat_lit 0) ((by decide +kernel)) Bool.false (ec41470_3772_1_1295 p Bool.false Bool.false (ec41470_3772_1_1122 p Bool.false (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3772_1_1008 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_117 p) (nat_lit 0) ec41470_3772_1_167 (ec41470_3772_1_1019 p) (ec41470_3772_1_1729 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.s p)).1)) (ec41470_3772_1_1934 p))))))

private theorem ec41470_3772_1_3291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.mul (Nat.succ (nat_lit 38399)) ec41470_3772_1_1766) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2133 p r ec41470_3772_1_1766 Bool.true (nat_lit 38399) (ec41470_3772_1_3290 p r)

private theorem ec41470_3772_1_3292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1656 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1769 ec41470_3772_1_1656) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1769 ec41470_3772_1_1656 Bool.true Bool.true (ec41470_3772_1_3291 p r)

private theorem ec41470_3772_1_3293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1634 ec41470_3772_1_1215) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3253 p r (ec41470_3772_1_3118 p r)

private theorem ec41470_3772_1_3294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1854 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1770 ec41470_3772_1_1854) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1770 ec41470_3772_1_1854 Bool.true Bool.true (ec41470_3772_1_3293 p r)

private theorem ec41470_3772_1_3295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1821 ec41470_3772_1_1848) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3257 p r (ec41470_3772_1_3119 p r)

private theorem ec41470_3772_1_3296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1822 ec41470_3772_1_1732) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3238 p r (ec41470_3772_1_3145 p r)

private theorem ec41470_3772_1_3297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1955 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1919 ec41470_3772_1_1955) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1919 ec41470_3772_1_1955 Bool.false Bool.true (ec41470_3772_1_3296 p r)

private theorem ec41470_3772_1_3298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1697 ec41470_3772_1_1690) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3191 p r (ec41470_3772_1_3198 p r)

private theorem ec41470_3772_1_3299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1903 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1857 ec41470_3772_1_1903) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1857 ec41470_3772_1_1903 Bool.false Bool.false (ec41470_3772_1_3298 p r)

private theorem ec41470_3772_1_3300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1565 ec41470_3772_1_1753) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3266 p r (ec41470_3772_1_3107 p r)

private theorem ec41470_3772_1_3301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1707 ec41470_3772_1_1602) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3171 p r (ec41470_3772_1_3250 p r)

private theorem ec41470_3772_1_3302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1844 ec41470_3772_1_1924) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3176 p r (ec41470_3772_1_3258 p r)

private theorem ec41470_3772_1_3305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1933 ec41470_3772_1_1915) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3172 p r (ec41470_3772_1_3268 p r)

private theorem ec41470_3772_1_3306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_1982 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_2058 ec41470_3772_1_1982) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_2058 ec41470_3772_1_1982 Bool.false Bool.true (ec41470_3772_1_3305 p r)

private theorem ec41470_3772_1_3307 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1645 ec41470_3772_1_1617) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3227 p r (ec41470_3772_1_3239 p r)

private theorem ec41470_3772_1_3308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1820 ec41470_3772_1_1824) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3249 p r (ec41470_3772_1_3220 p r)

private theorem ec41470_3772_1_3309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1736 ec41470_3772_1_1781) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3138 p r (ec41470_3772_1_3284 p r)

private theorem ec41470_3772_1_3310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1835 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1904 ec41470_3772_1_1835) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1904 ec41470_3772_1_1835 Bool.false Bool.false (ec41470_3772_1_3309 p r)

private theorem ec41470_3772_1_3311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1859 ec41470_3772_1_1813) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3270 p r (ec41470_3772_1_3252 p r)

private theorem ec41470_3772_1_3312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1872 ec41470_3772_1_1909) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3281 p r (ec41470_3772_1_3199 p r)

private theorem ec41470_3772_1_3313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1857 ec41470_3772_1_1903) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3299 p r (ec41470_3772_1_3213 p r)

private theorem ec41470_3772_1_3314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_2034 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1995 ec41470_3772_1_2034) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1995 ec41470_3772_1_2034 Bool.false Bool.true (ec41470_3772_1_3313 p r)

private theorem ec41470_3772_1_3315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1769 ec41470_3772_1_1656) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3292 p r (ec41470_3772_1_3261 p r)

private theorem ec41470_3772_1_3316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1897 ec41470_3772_1_1845) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3228 p r (ec41470_3772_1_3301 p r)

private theorem ec41470_3772_1_3317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1839 ec41470_3772_1_1980) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3286 p r (ec41470_3772_1_3271 p r)

private theorem ec41470_3772_1_3318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_1986 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1989 ec41470_3772_1_1986) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1989 ec41470_3772_1_1986 Bool.false Bool.false (ec41470_3772_1_3316 p r)

private theorem ec41470_3772_1_3319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_2066 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_2057 ec41470_3772_1_2066) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_2057 ec41470_3772_1_2066 Bool.true Bool.false (ec41470_3772_1_3317 p r)

private theorem ec41470_3772_1_3320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1932 ec41470_3772_1_1954) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3179 p r (ec41470_3772_1_3311 p r)

private theorem ec41470_3772_1_3321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_1914 ec41470_3772_1_2005) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3279 p r (ec41470_3772_1_3302 p r)

private theorem ec41470_3772_1_3322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_2112 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_2072 ec41470_3772_1_2112) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_2072 ec41470_3772_1_2112 Bool.true Bool.true (ec41470_3772_1_3321 p r)

private theorem ec41470_3772_1_3323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1770 ec41470_3772_1_1854) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3294 p r (ec41470_3772_1_3300 p r)

private theorem ec41470_3772_1_3324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_2003 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1937 ec41470_3772_1_2003) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_1937 ec41470_3772_1_2003 Bool.true Bool.false (ec41470_3772_1_3323 p r)

private theorem ec41470_3772_1_3325 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1862 ec41470_3772_1_1939) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3289 p r (ec41470_3772_1_3308 p r)

private theorem ec41470_3772_1_3326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1800 ec41470_3772_1_1873) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3278 p r (ec41470_3772_1_3315 p r)

private theorem ec41470_3772_1_3327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1904 ec41470_3772_1_1835) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3310 p r (ec41470_3772_1_3307 p r)

private theorem ec41470_3772_1_3328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1937 ec41470_3772_1_2003) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3324 p r (ec41470_3772_1_3312 p r)

private theorem ec41470_3772_1_3332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_2101 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_2093 ec41470_3772_1_2101) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_2093 ec41470_3772_1_2101 Bool.true Bool.false (ec41470_3772_1_3328 p r)

private theorem ec41470_3772_1_3333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1919 ec41470_3772_1_1955) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3297 p r (ec41470_3772_1_3326 p r)

private theorem ec41470_3772_1_3334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_2057 ec41470_3772_1_2066) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3319 p r (ec41470_3772_1_3320 p r)

private theorem ec41470_3772_1_3335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) ec41470_3772_1_2146 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2077 p r) (Nat.add ec41470_3772_1_2138 ec41470_3772_1_2146) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2084 p r ec41470_3772_1_2138 ec41470_3772_1_2146 Bool.true Bool.true (ec41470_3772_1_3334 p r)

private theorem ec41470_3772_1_3340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1995 ec41470_3772_1_2034) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3314 p r (ec41470_3772_1_3325 p r)

private theorem ec41470_3772_1_3341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_2140 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_2111 ec41470_3772_1_2140) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_2111 ec41470_3772_1_2140 Bool.true Bool.true (ec41470_3772_1_3340 p r)

private theorem ec41470_3772_1_3342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_1989 ec41470_3772_1_1986) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3318 p r (ec41470_3772_1_3327 p r)

private theorem ec41470_3772_1_3343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_2093 ec41470_3772_1_2101) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3332 p r (ec41470_3772_1_3342 p r)

private theorem ec41470_3772_1_3344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) ec41470_3772_1_2155 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add ec41470_3772_1_2145 ec41470_3772_1_2155) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r ec41470_3772_1_2145 ec41470_3772_1_2155 Bool.true Bool.true (ec41470_3772_1_3343 p r)

private theorem ec41470_3772_1_3345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2123 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2127 p r

private theorem ec41470_3772_1_3347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (ec41470_3772_1_25 (ec41470_3772_1_1321 p r) (ec41470_3772_1_1457 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (ec41470_3772_1_25 (ec41470_3772_1_1321 p r) (ec41470_3772_1_1457 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 237684487542430331162693712851077693440) ec41470_3772_1_1064 (ec41470_3772_1_2071 p r) (Nat.add ec41470_3772_1_2138 ec41470_3772_1_2146) (ec41470_3772_1_3335 p r (ec41470_3772_1_3322 p r (ec41470_3772_1_3306 p r (ec41470_3772_1_3267 p r (ec41470_3772_1_3153 p r (ec41470_3772_1_2080 p r ec41470_3772_1_1719 Bool.false (nat_lit 4915199) (ec41470_3772_1_3189 p r (ec41470_3772_1_145 (ec41470_3772_1_898 p r) (ec41470_3772_1_1092 p) (ec41470_3772_1_2157 p r) (ec41470_3772_1_3226 p r (ec41470_3772_1_3344 p r (ec41470_3772_1_3341 p r (ec41470_3772_1_3345 p r ec41470_3772_1_2065 ec41470_3772_1_2062 Bool.true Bool.true (ec41470_3772_1_3345 p r ec41470_3772_1_1929 ec41470_3772_1_1950 Bool.true Bool.false (ec41470_3772_1_3211 p r (ec41470_3772_1_2133 p r ec41470_3772_1_1767 Bool.true (nat_lit 76799) (ec41470_3772_1_2936 p r (ec41470_3772_1_1472 p (ec41470_3772_1_3346 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec41470_3772_1_3346 p r) (ec41470_3772_1_1457 p) h) (ec41470_3772_1_2166 p))))) (ec41470_3772_1_3295 p r)) (ec41470_3772_1_3333 p r))))))))))))) ((by decide +kernel))

private theorem ec41470_3772_1_3348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), ec41470_3772_1_25 (ec41470_3772_1_1321 p r) (ec41470_3772_1_1457 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @Classical.byContradiction (ec41470_3772_1_25 (ec41470_3772_1_1321 p r) (ec41470_3772_1_1457 p)) (ec41470_3772_1_3347 p r)

private theorem ec41470_3772_1_3349_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), ec41470_3772_1_25 (ec41470_3772_1_1228 p) (ec41470_3772_1_1457 p) → And (ec41470_3772_1_25 (ec41470_3772_1_1321 p r) (ec41470_3772_1_1457 p)) (ec41470_3772_1_25 (ec41470_3772_1_1228 p) (ec41470_3772_1_1457 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @And.intro (ec41470_3772_1_25 (ec41470_3772_1_1321 p r) (ec41470_3772_1_1457 p)) (ec41470_3772_1_25 (ec41470_3772_1_1228 p) (ec41470_3772_1_1457 p)) (ec41470_3772_1_3348 p r)

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3772_1_3349_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3772_1_3349_q842_oai
