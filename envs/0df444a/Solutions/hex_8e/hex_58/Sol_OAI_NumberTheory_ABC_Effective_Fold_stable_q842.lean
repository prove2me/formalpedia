-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.stable_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:32:00.836375+00:00
-- url     : https://prove2.me/submissions/4e934952-d746-4421-99b2-44fbc706fe90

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
import Theorems.hex_14.hex_9a.Thm_OAI_NumberTheory_ABC_Effective_Fold_ec83087_3744_1_1139_q842
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_21.hex_2c.Thm_OAI_NumberTheory_ABC_Transport_Box_match_right_q842
import Theorems.hex_8c.hex_cf.Thm_OAI_NumberTheory_ABC_Transport_BoxAux_Scales_of_ge_q842
import Theorems.hex_32.hex_9b.Thm_OAI_NumberTheory_ABC_Transport_BoxAux_bound_dil_sub_q842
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
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_32.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_inv_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_85.hex_e0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_d7.hex_94.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_right_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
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

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_CongruenceBridge
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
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

section

variable {M I J : Type} [Fintype I] [Fintype J] {h e d : ℝ}

private lemma match_mono {x y : I → M} (m : Match x y e) (he : e ≤ d) :
    Match x y d :=
  m.imp fun _ hi => hi.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))

end

/-! ## The padded list -/

section

variable {p : Params} {L : ℝ} {m ν : ℕ}

local notation "W" => p.X ^ 20  -- letter truncation, larger than masks being compared
local notation "ε" => 1 / p.X ^ 70  -- per-operation leakage or mismatch allowance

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

private theorem ec83087_3744_1_97 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 8) (nat_lit 3) (nat_lit 2) ((by decide +kernel))

private theorem ec83087_3744_1_327 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec83087_3744_1_258 ec83087_3744_1_39) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec83087_3744_1_39) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec83087_3744_1_39) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec83087_3744_1_258 ec83087_3744_1_39 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec83087_3744_1_331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec83087_3744_1_268 (ec83087_3744_1_41 p)) (ec83087_3744_1_41 p) Bool.false (nat_lit 8) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_3744_1_268 (ec83087_3744_1_41 p) Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 8))

private theorem ec83087_3744_1_501 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_3744_1_46 ec83087_3744_1_450 ec83087_3744_1_46 ec83087_3744_1_450 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec83087_3744_1_46 ec83087_3744_1_450

private theorem ec83087_3744_1_503 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_3744_1_46 ec83087_3744_1_450 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_3744_1_46 ec83087_3744_1_450) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_46 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec83087_3744_1_46 ec83087_3744_1_450

private theorem ec83087_3744_1_508 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_3744_1_46 ec83087_3744_1_450 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_3744_1_46 ec83087_3744_1_450) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_46 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec83087_3744_1_46 ec83087_3744_1_450

private theorem ec83087_3744_1_667 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_3744_1_46 ec83087_3744_1_450 ec83087_3744_1_2 ec83087_3744_1_172 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec83087_3744_1_46 ec83087_3744_1_450 ec83087_3744_1_2 ec83087_3744_1_360 ec83087_3744_1_172 ec83087_3744_1_501

private theorem ec83087_3744_1_795 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3744_1_360 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec83087_3744_1_46 ec83087_3744_1_450 (Nat.add ec83087_3744_1_190 ec83087_3744_1_262) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3744_1_360 (nat_lit 0) (ec83087_3744_1_68 ec83087_3744_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_3744_1_505) (ec83087_3744_1_503 ec83087_3744_1_2 ec83087_3744_1_360 ec83087_3744_1_172 ec83087_3744_1_501) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_3744_1_505 ec83087_3744_1_190 ec83087_3744_1_262 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_3744_1_505 ec83087_3744_1_133 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_3744_1_505 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3744_1_59 (nat_lit 0) ec83087_3744_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_3744_1_505) (ec83087_3744_1_508 (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_3744_1_667) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_3744_1_505 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec83087_3744_1_59) ec83087_3744_1_360 ec83087_3744_1_128 ec83087_3744_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_3744_1_505 ec83087_3744_1_59 ec83087_3744_1_78 (nat_lit 10000000000) (ec83087_3744_1_503 (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_3744_1_667)) (ec83087_3744_1_508 ec83087_3744_1_2 ec83087_3744_1_360 ec83087_3744_1_172 ec83087_3744_1_501) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_3744_1_360 ec83087_3744_1_59 Bool.false (nat_lit 10000000000) (nat_lit 0) ec83087_3744_1_327)))

private theorem ec83087_3744_1_796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_3744_1_41 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3744_1_360 (ec83087_3744_1_41 p) ec83087_3744_1_795 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec83087_3744_1_798 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_41 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec83087_3744_1_333 p) (ec83087_3744_1_41 p) Bool.false (nat_lit 8) (nat_lit 1) (ec83087_3744_1_331 p) ((by decide +kernel))).1 (ec83087_3744_1_796 p)

private theorem ec83087_3808_1_12 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2.1

private theorem ec83087_3808_1_14 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec83087_3808_1_61 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_3808_1_21)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_3808_1_21)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_3808_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_3808_1_21) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_3808_1_14 p ec83087_3808_1_21 ((by decide +kernel))).2

private theorem ec83087_3808_1_62 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_3808_1_24)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_3808_1_24)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_3808_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_3808_1_24) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_3808_1_14 p ec83087_3808_1_24 ((by decide +kernel))).2

private theorem ec83087_3808_1_78 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_3808_1_70 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3808_1_70 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3808_1_70 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_3808_1_70 p))) (And (@LT.lt Real Real.instLT (ec83087_3808_1_70 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec83087_3808_1_70 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3808_1_70 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_3808_1_70 p))) (@LE.le Real Real.instLE (ec83087_3808_1_70 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec83087_3808_1_70 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_3808_1_70 p)

private theorem ec83087_3808_1_85 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_3808_1_84 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_3808_1_84 p))) (ec83087_3808_1_84 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_3808_1_84 p)

private theorem ec83087_3808_1_89 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_3808_1_82 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_3808_1_82 p))) (ec83087_3808_1_82 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_3808_1_82 p)

private theorem ec83087_3808_1_90 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_3808_1_84 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_3808_1_85 p).1

private theorem ec83087_3808_1_99 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec83087_3808_1_68 ec83087_3808_1_25) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec83087_3808_1_25) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec83087_3808_1_25) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec83087_3808_1_68 ec83087_3808_1_25 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec83087_3808_1_100 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec83087_3808_1_71 (ec83087_3808_1_26 p)) (ec83087_3808_1_26 p) Bool.false (nat_lit 8) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_3808_1_71 (ec83087_3808_1_26 p) Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 8))

private theorem ec83087_3808_1_106 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_3808_1_101 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3808_1_101 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3808_1_101 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_3808_1_101 p))) (And (@LT.lt Real Real.instLT (ec83087_3808_1_101 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec83087_3808_1_101 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3808_1_101 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_3808_1_101 p))) (@LE.le Real Real.instLE (ec83087_3808_1_101 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec83087_3808_1_101 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_3808_1_101 p)

private theorem ec83087_3808_1_107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3808_1_101 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_3808_1_101 p))) (And (@LT.lt Real Real.instLT (ec83087_3808_1_101 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec83087_3808_1_101 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3808_1_101 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_3808_1_101 p))) (@LE.le Real Real.instLE (ec83087_3808_1_101 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec83087_3808_1_101 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_3808_1_106 p).2

private theorem ec83087_3808_1_116 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3808_1_108 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LT.lt Real Real.instLT (ec83087_3808_1_108 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3808_1_108 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec83087_3808_1_108 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3808_1_108 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LE.le Real Real.instLE (ec83087_3808_1_108 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3808_1_108 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_3808_1_108 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LE.le Real Real.instLE L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3808_1_108 p) → @LE.le Real Real.instLE (ec83087_3808_1_108 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3808_1_108 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3808_1_108 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false L (ec83087_3808_1_108 p)

private theorem ec83087_3808_1_119 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3808_1_108 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LE.le Real Real.instLE (ec83087_3808_1_108 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3808_1_108 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_3808_1_108 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LE.le Real Real.instLE L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3808_1_108 p) → @LE.le Real Real.instLE (ec83087_3808_1_108 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3808_1_108 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3808_1_108 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3808_1_108 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ (ec83087_3808_1_116 p L).2.2.2.2

private theorem ec83087_3808_1_133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec83087_3808_1_23 (ec83087_3808_1_126 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec83087_3808_1_23 (ec83087_3808_1_126 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_23 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 36) ec83087_3808_1_23 (ec83087_3808_1_126 p)

private theorem ec83087_3808_1_134 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec83087_3808_1_23 (ec83087_3808_1_126 p) ec83087_3808_1_23 (ec83087_3808_1_126 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 36) ec83087_3808_1_23 (ec83087_3808_1_126 p)

private theorem ec83087_3808_1_135 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec83087_3808_1_23 (ec83087_3808_1_126 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec83087_3808_1_23 (ec83087_3808_1_126 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_23 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 36) ec83087_3808_1_23 (ec83087_3808_1_126 p)

private theorem ec83087_3808_1_137 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_132 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_3808_1_132 p)

private theorem ec83087_3808_1_138 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_132 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_3808_1_132 p)

private theorem ec83087_3808_1_139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_3808_1_87 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_3808_1_90 p) (ec83087_3808_1_12 p)

private theorem ec83087_3808_1_143 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_3808_1_22 ec83087_3808_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_3808_1_22 ec83087_3808_1_131) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_22 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec83087_3808_1_22 ec83087_3808_1_131

private theorem ec83087_3808_1_145 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_3808_1_22 ec83087_3808_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_3808_1_22 ec83087_3808_1_131) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_22 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec83087_3808_1_22 ec83087_3808_1_131

private theorem ec83087_3808_1_146 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_3808_1_22 ec83087_3808_1_131 ec83087_3808_1_22 ec83087_3808_1_131 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec83087_3808_1_22 ec83087_3808_1_131

private theorem ec83087_3808_1_151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_132 p) ec83087_3808_1_45 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_132 p) (Nat.mul (Nat.succ n) ec83087_3808_1_45) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_3808_1_132 p) ec83087_3808_1_45

private theorem ec83087_3808_1_162 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_3808_1_24) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_3808_1_62 p).1 (ec83087_3808_1_139 p)

private theorem ec83087_3808_1_190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_132 p) ec83087_3808_1_59 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_132 p) ec83087_3808_1_72 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_132 p) (Nat.add ec83087_3808_1_59 ec83087_3808_1_72) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_3808_1_132 p) ec83087_3808_1_59 ec83087_3808_1_72

private theorem ec83087_3808_1_202 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec83087_3808_1_110 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec83087_3808_1_81 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_3808_1_110 p) (ec83087_3808_1_81 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_3808_1_35 (ec83087_3808_1_81 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

private theorem ec83087_3808_1_246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec83087_3808_1_23 (ec83087_3808_1_126 p) ec83087_3808_1_9 (ec83087_3808_1_54 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 36) ec83087_3808_1_23 (ec83087_3808_1_126 p) ec83087_3808_1_9 (ec83087_3808_1_101 p) (ec83087_3808_1_54 p) (ec83087_3808_1_134 p)

private theorem ec83087_3808_1_247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec83087_3808_1_23 (ec83087_3808_1_126 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_101 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_23 ec83087_3808_1_9) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3808_1_135 p ec83087_3808_1_9 (ec83087_3808_1_101 p) (ec83087_3808_1_54 p) (ec83087_3808_1_134 p)

private theorem ec83087_3808_1_259 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_3808_1_22 ec83087_3808_1_131 ec83087_3808_1_3 ec83087_3808_1_57 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec83087_3808_1_22 ec83087_3808_1_131 ec83087_3808_1_3 ec83087_3808_1_112 ec83087_3808_1_57 ec83087_3808_1_146

private theorem ec83087_3808_1_286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec83087_3808_1_23 (ec83087_3808_1_126 p)) (ec83087_3808_1_26 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_23 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3808_1_133 p (nat_lit 1) (ec83087_3808_1_26 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec83087_3808_1_246 p)

private theorem ec83087_3808_1_331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_132 p) (Nat.add ec83087_3808_1_46 ec83087_3808_1_51) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_3808_1_132 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec83087_3808_1_26 p)) (ec83087_3808_1_101 p) ec83087_3808_1_46 ec83087_3808_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_3808_1_132 p) (ec83087_3808_1_26 p) ec83087_3808_1_43 (nat_lit 8) (ec83087_3808_1_135 p (nat_lit 1) (ec83087_3808_1_26 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec83087_3808_1_246 p))) (ec83087_3808_1_133 p ec83087_3808_1_9 (ec83087_3808_1_101 p) (ec83087_3808_1_54 p) (ec83087_3808_1_134 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_3808_1_101 p) (ec83087_3808_1_26 p) Bool.false (nat_lit 8) (nat_lit 0) (ec83087_3808_1_100 p))

private theorem ec83087_3808_1_352 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3808_1_112 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec83087_3808_1_22 ec83087_3808_1_131 (Nat.add ec83087_3808_1_58 ec83087_3808_1_67) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3808_1_112 (nat_lit 0) (ec83087_3808_1_32 ec83087_3808_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_3808_1_144) (ec83087_3808_1_143 ec83087_3808_1_3 ec83087_3808_1_112 ec83087_3808_1_57 ec83087_3808_1_146) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_3808_1_144 ec83087_3808_1_58 ec83087_3808_1_67 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_3808_1_144 ec83087_3808_1_53 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_3808_1_144 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3808_1_35 (nat_lit 0) ec83087_3808_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_3808_1_144) (ec83087_3808_1_145 (nat_lit 1) ec83087_3808_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_3808_1_259) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_3808_1_144 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec83087_3808_1_35) ec83087_3808_1_112 ec83087_3808_1_48 ec83087_3808_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_3808_1_144 ec83087_3808_1_35 ec83087_3808_1_36 (nat_lit 10000000000) (ec83087_3808_1_143 (nat_lit 1) ec83087_3808_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_3808_1_259)) (ec83087_3808_1_145 ec83087_3808_1_3 ec83087_3808_1_112 ec83087_3808_1_57 ec83087_3808_1_146) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_3808_1_112 ec83087_3808_1_35 Bool.false (nat_lit 10000000000) (nat_lit 0) ec83087_3808_1_99)))

private theorem ec83087_3808_1_354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_3808_1_26 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3808_1_112 (ec83087_3808_1_26 p) ec83087_3808_1_352 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec83087_3808_1_356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)

private theorem ec83087_3808_1_357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)

private theorem ec83087_3808_1_358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)

private theorem ec83087_3808_1_359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_142 (ec83087_3808_1_353 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)

private theorem ec83087_3808_1_361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_3808_1_360 p L)

private theorem ec83087_3808_1_362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_3808_1_360 p L)

private theorem ec83087_3808_1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_3808_1_360 p L)

private theorem ec83087_3808_1_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_3808_1_360 p L)

private theorem ec83087_3808_1_365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_3808_1_360 p L)

private theorem ec83087_3808_1_366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_3808_1_360 p L)

private theorem ec83087_3808_1_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_3808_1_360 p L)

private theorem ec83087_3808_1_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec83087_3808_1_360 p L)

private theorem ec83087_3808_1_369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_3808_1_360 p L)

private theorem ec83087_3808_1_370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_3808_1_360 p L)

private theorem ec83087_3808_1_371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_3808_1_360 p L)

private theorem ec83087_3808_1_375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_141 (ec83087_3808_1_351 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_141 (ec83087_3808_1_124 p L) (ec83087_3808_1_351 p L) (ec83087_3808_1_359 p L)

private theorem ec83087_3808_1_376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_140 (ec83087_3808_1_350 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_140 (ec83087_3808_1_122 p L) (ec83087_3808_1_350 p L) (ec83087_3808_1_375 p L)

private theorem ec83087_3808_1_377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) ec83087_3808_1_44 ec83087_3808_1_154 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_122 p L) ec83087_3808_1_44) (Nat.add ec83087_3808_1_231 ec83087_3808_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_364 p L (ec83087_3808_1_122 p L) ec83087_3808_1_44 ec83087_3808_1_231 ec83087_3808_1_154 (ec83087_3808_1_356 p L ec83087_3808_1_140 (ec83087_3808_1_122 p L) (ec83087_3808_1_350 p L) (ec83087_3808_1_375 p L))

private theorem ec83087_3808_1_378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_3808_1_168 p L)) ec83087_3808_1_230 → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_3808_1_168 p L)) (ec83087_3808_1_122 p L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_232 ec83087_3808_1_230) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_363 p L (ec83087_3808_1_122 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_3808_1_168 p L)) ec83087_3808_1_232 ec83087_3808_1_230 (ec83087_3808_1_358 p L ec83087_3808_1_140 (ec83087_3808_1_122 p L) (ec83087_3808_1_350 p L) (ec83087_3808_1_375 p L))

private theorem ec83087_3808_1_379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_168 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_136 (ec83087_3808_1_168 p L) (ec83087_3808_1_349 p L) (ec83087_3808_1_376 p L)

private theorem ec83087_3808_1_380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (ec83087_3808_1_168 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_136 (ec83087_3808_1_168 p L) (ec83087_3808_1_349 p L) (ec83087_3808_1_376 p L)

private theorem ec83087_3808_1_381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_136 (ec83087_3808_1_349 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_136 (ec83087_3808_1_168 p L) (ec83087_3808_1_349 p L) (ec83087_3808_1_376 p L)

private theorem ec83087_3808_1_382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_3808_1_168 p L)) (Nat.mul (nat_lit 2) ec83087_3808_1_228) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_367 p L (ec83087_3808_1_168 p L) ec83087_3808_1_228 (nat_lit 2) (ec83087_3808_1_380 p L)

private theorem ec83087_3808_1_383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (ec83087_3808_1_76 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_130) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_130 (ec83087_3808_1_76 p) (ec83087_3808_1_348 p L) (ec83087_3808_1_381 p L)

private theorem ec83087_3808_1_384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_130 (ec83087_3808_1_348 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_130 (ec83087_3808_1_76 p) (ec83087_3808_1_348 p L) (ec83087_3808_1_381 p L)

private theorem ec83087_3808_1_385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_76 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_130) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_130 (ec83087_3808_1_76 p) (ec83087_3808_1_348 p L) (ec83087_3808_1_381 p L)

private theorem ec83087_3808_1_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_76 p))) ec83087_3808_1_227 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_368 p L (ec83087_3808_1_76 p) ec83087_3808_1_227 (ec83087_3808_1_383 p L)

private theorem ec83087_3808_1_387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) (ec83087_3808_1_17 p)) ec83087_3808_1_204 → @Eq Real (ec83087_3808_1_76 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) (ec83087_3808_1_17 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_226 ec83087_3808_1_204) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_369 p L (ec83087_3808_1_76 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) (ec83087_3808_1_17 p)) ec83087_3808_1_226 ec83087_3808_1_204 (ec83087_3808_1_385 p L)

private theorem ec83087_3808_1_388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_129 (ec83087_3808_1_346 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_129 (ec83087_3808_1_91 p) (ec83087_3808_1_346 p L) (ec83087_3808_1_384 p L)

private theorem ec83087_3808_1_389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (ec83087_3808_1_91 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_129) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_129 (ec83087_3808_1_91 p) (ec83087_3808_1_346 p L) (ec83087_3808_1_384 p L)

private theorem ec83087_3808_1_390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_91 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_129) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_129 (ec83087_3808_1_91 p) (ec83087_3808_1_346 p L) (ec83087_3808_1_384 p L)

private theorem ec83087_3808_1_391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (ec83087_3808_1_91 p) ec83087_3808_1_225 → @Eq Real (ec83087_3808_1_91 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_76 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_227 ec83087_3808_1_225) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_363 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_76 p)) (ec83087_3808_1_91 p) ec83087_3808_1_227 ec83087_3808_1_225 (ec83087_3808_1_386 p L)

private theorem ec83087_3808_1_392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (ec83087_3808_1_114 p) ec83087_3808_1_180 → @Eq Real (ec83087_3808_1_114 p) (ec83087_3808_1_91 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_223 ec83087_3808_1_180) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_363 p L (ec83087_3808_1_91 p) (ec83087_3808_1_114 p) ec83087_3808_1_223 ec83087_3808_1_180 (ec83087_3808_1_390 p L)

private theorem ec83087_3808_1_393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (ec83087_3808_1_42 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_128 (ec83087_3808_1_42 p) (ec83087_3808_1_344 p L) (ec83087_3808_1_388 p L)

private theorem ec83087_3808_1_394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_128 (ec83087_3808_1_344 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_128 (ec83087_3808_1_42 p) (ec83087_3808_1_344 p L) (ec83087_3808_1_388 p L)

private theorem ec83087_3808_1_395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_42 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_128 (ec83087_3808_1_42 p) (ec83087_3808_1_344 p L) (ec83087_3808_1_388 p L)

private theorem ec83087_3808_1_396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_3808_1_42 p))) (Nat.mul (nat_lit 10000) ec83087_3808_1_220) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_365 p L (ec83087_3808_1_42 p) ec83087_3808_1_220 (nat_lit 10000) (ec83087_3808_1_395 p L)

private theorem ec83087_3808_1_397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_125 (ec83087_3808_1_92 p) (ec83087_3808_1_343 p L) (ec83087_3808_1_394 p L)

private theorem ec83087_3808_1_398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (ec83087_3808_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_125 (ec83087_3808_1_92 p) (ec83087_3808_1_343 p L) (ec83087_3808_1_394 p L)

private theorem ec83087_3808_1_399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_125 (ec83087_3808_1_343 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_125 (ec83087_3808_1_92 p) (ec83087_3808_1_343 p L) (ec83087_3808_1_394 p L)

private theorem ec83087_3808_1_400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_3808_1_168 p L)) (ec83087_3808_1_122 p L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_232 ec83087_3808_1_230) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_378 p L (ec83087_3808_1_382 p L)

private theorem ec83087_3808_1_401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_232 ec83087_3808_1_230) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_400 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_3808_1_168 p L) (ec83087_3808_1_121 p L) Bool.false (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right_q842 (ec83087_3808_1_121 p L) ec83087_3808_1_83 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv_q842 ec83087_3808_1_74 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2)))))

private theorem ec83087_3808_1_402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (ec83087_3808_1_92 p) ec83087_3808_1_218 → @Eq Real (ec83087_3808_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_3808_1_42 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_224 ec83087_3808_1_218) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_363 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_3808_1_42 p)) (ec83087_3808_1_92 p) ec83087_3808_1_224 ec83087_3808_1_218 (ec83087_3808_1_396 p L)

private theorem ec83087_3808_1_403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3808_1_92 p))) (Nat.mul (nat_lit 65536) ec83087_3808_1_217) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_365 p L (ec83087_3808_1_92 p) ec83087_3808_1_217 (nat_lit 65536) (ec83087_3808_1_397 p L)

private theorem ec83087_3808_1_404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (ec83087_3808_1_38 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_123) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_123 (ec83087_3808_1_38 p) (ec83087_3808_1_341 p L) (ec83087_3808_1_399 p L)

private theorem ec83087_3808_1_405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_123 (ec83087_3808_1_341 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_123 (ec83087_3808_1_38 p) (ec83087_3808_1_341 p L) (ec83087_3808_1_399 p L)

private theorem ec83087_3808_1_406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_38 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_123) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_123 (ec83087_3808_1_38 p) (ec83087_3808_1_341 p L) (ec83087_3808_1_399 p L)

private theorem ec83087_3808_1_407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 24)) ec83087_3808_1_294) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_294 Bool.false (nat_lit 24) (ec83087_3808_1_401 p L)

private theorem ec83087_3808_1_408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_84 p) ec83087_3808_1_44) ec83087_3808_1_250 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3808_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_84 p) ec83087_3808_1_44) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_219 ec83087_3808_1_250) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_366 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3808_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_84 p) ec83087_3808_1_44) ec83087_3808_1_219 ec83087_3808_1_250 (ec83087_3808_1_403 p L)

private theorem ec83087_3808_1_409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_3808_1_38 p))) (Nat.mul (nat_lit 300) ec83087_3808_1_213) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_365 p L (ec83087_3808_1_38 p) ec83087_3808_1_213 (nat_lit 300) (ec83087_3808_1_406 p L)

private theorem ec83087_3808_1_410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) ec83087_3808_1_19 ec83087_3808_1_174 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_38 p) ec83087_3808_1_19) (Nat.add ec83087_3808_1_214 ec83087_3808_1_174) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_364 p L (ec83087_3808_1_38 p) ec83087_3808_1_19 ec83087_3808_1_214 ec83087_3808_1_174 (ec83087_3808_1_404 p L)

private theorem ec83087_3808_1_411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_242 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_295 ec83087_3808_1_242) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L ec83087_3808_1_295 ec83087_3808_1_242 Bool.false Bool.false (ec83087_3808_1_407 p L)

private theorem ec83087_3808_1_412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_120 (ec83087_3808_1_340 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_120 (ec83087_3808_1_93 p) (ec83087_3808_1_340 p L) (ec83087_3808_1_405 p L)

private theorem ec83087_3808_1_413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_93 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_120) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_120 (ec83087_3808_1_93 p) (ec83087_3808_1_340 p L) (ec83087_3808_1_405 p L)

private theorem ec83087_3808_1_414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (ec83087_3808_1_93 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_120) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_120 (ec83087_3808_1_93 p) (ec83087_3808_1_340 p L) (ec83087_3808_1_405 p L)

private theorem ec83087_3808_1_415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (ec83087_3808_1_93 p) ec83087_3808_1_211 → @Eq Real (ec83087_3808_1_93 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_3808_1_38 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_216 ec83087_3808_1_211) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_363 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_3808_1_38 p)) (ec83087_3808_1_93 p) ec83087_3808_1_216 ec83087_3808_1_211 (ec83087_3808_1_409 p L)

private theorem ec83087_3808_1_416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3808_1_93 p))) (Nat.mul (nat_lit 65536) ec83087_3808_1_212) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_365 p L (ec83087_3808_1_93 p) ec83087_3808_1_212 (nat_lit 65536) (ec83087_3808_1_413 p L)

private theorem ec83087_3808_1_417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_118 (ec83087_3808_1_336 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_118 (ec83087_3808_1_173 p L) (ec83087_3808_1_336 p L) (ec83087_3808_1_412 p L)

private theorem ec83087_3808_1_418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_173 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_118) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_118 (ec83087_3808_1_173 p L) (ec83087_3808_1_336 p L) (ec83087_3808_1_412 p L)

private theorem ec83087_3808_1_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (ec83087_3808_1_173 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_118) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_118 (ec83087_3808_1_173 p L) (ec83087_3808_1_336 p L) (ec83087_3808_1_412 p L)

private theorem ec83087_3808_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_82 p) ec83087_3808_1_44) ec83087_3808_1_245 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3808_1_93 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_82 p) ec83087_3808_1_44) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_215 ec83087_3808_1_245) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_366 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3808_1_93 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_82 p) ec83087_3808_1_44) ec83087_3808_1_215 ec83087_3808_1_245 (ec83087_3808_1_416 p L)

private theorem ec83087_3808_1_421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_168 p L)) ec83087_3808_1_229 → @Eq Real (ec83087_3808_1_173 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_168 p L)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_209 ec83087_3808_1_229) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_369 p L (ec83087_3808_1_173 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_168 p L)) ec83087_3808_1_209 ec83087_3808_1_229 (ec83087_3808_1_418 p L)

private theorem ec83087_3808_1_422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (ec83087_3808_1_179 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_115 (ec83087_3808_1_179 p L) (ec83087_3808_1_333 p L) (ec83087_3808_1_417 p L)

private theorem ec83087_3808_1_423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_179 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_115 (ec83087_3808_1_179 p L) (ec83087_3808_1_333 p L) (ec83087_3808_1_417 p L)

private theorem ec83087_3808_1_424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_115 (ec83087_3808_1_333 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_115 (ec83087_3808_1_179 p L) (ec83087_3808_1_333 p L) (ec83087_3808_1_417 p L)

private theorem ec83087_3808_1_425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (ec83087_3808_1_173 p L) ec83087_3808_1_210 → @Eq Real (ec83087_3808_1_179 p L) (ec83087_3808_1_173 p L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_208 ec83087_3808_1_210) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_369 p L (ec83087_3808_1_179 p L) (ec83087_3808_1_173 p L) ec83087_3808_1_208 ec83087_3808_1_210 (ec83087_3808_1_423 p L)

private theorem ec83087_3808_1_426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3808_1_91 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_76 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_227 ec83087_3808_1_225) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_391 p L (ec83087_3808_1_389 p L)

private theorem ec83087_3808_1_427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_227 ec83087_3808_1_225) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_426 p L (ec83087_3808_1_78 p).1

private theorem ec83087_3808_1_428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_111 (ec83087_3808_1_332 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_111 (ec83087_3808_1_77 p) (ec83087_3808_1_332 p L) (ec83087_3808_1_424 p L)

private theorem ec83087_3808_1_429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (ec83087_3808_1_77 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_111) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_111 (ec83087_3808_1_77 p) (ec83087_3808_1_332 p L) (ec83087_3808_1_424 p L)

private theorem ec83087_3808_1_430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_77 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_111) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_111 (ec83087_3808_1_77 p) (ec83087_3808_1_332 p L) (ec83087_3808_1_424 p L)

private theorem ec83087_3808_1_431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 49)) ec83087_3808_1_291) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_291 Bool.false (nat_lit 49) (ec83087_3808_1_427 p L)

private theorem ec83087_3808_1_432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (ec83087_3808_1_11 L) ec83087_3808_1_156 → @LE.le Real Real.instLE (ec83087_3808_1_77 p) (ec83087_3808_1_11 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_206 ec83087_3808_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_370 p L (ec83087_3808_1_77 p) (ec83087_3808_1_11 L) ec83087_3808_1_206 ec83087_3808_1_156 (ec83087_3808_1_430 p L)

private theorem ec83087_3808_1_433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (ec83087_3808_1_17 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_105 (ec83087_3808_1_17 p) (ec83087_3808_1_330 p L) (ec83087_3808_1_428 p L)

private theorem ec83087_3808_1_434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_105 (ec83087_3808_1_330 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_105 (ec83087_3808_1_17 p) (ec83087_3808_1_330 p L) (ec83087_3808_1_428 p L)

private theorem ec83087_3808_1_435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_17 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_105 (ec83087_3808_1_17 p) (ec83087_3808_1_330 p L) (ec83087_3808_1_428 p L)

private theorem ec83087_3808_1_436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) (ec83087_3808_1_17 p)) (Nat.mul (nat_lit 70) ec83087_3808_1_201) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_367 p L (ec83087_3808_1_17 p) ec83087_3808_1_201 (nat_lit 70) (ec83087_3808_1_433 p L)

private theorem ec83087_3808_1_437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec83087_3808_1_17 p))) (Nat.mul (nat_lit 100) ec83087_3808_1_200) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_365 p L (ec83087_3808_1_17 p) ec83087_3808_1_200 (nat_lit 100) (ec83087_3808_1_435 p L)

private theorem ec83087_3808_1_438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_84 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_102) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_102 (ec83087_3808_1_84 p) (ec83087_3808_1_328 p L) (ec83087_3808_1_434 p L)

private theorem ec83087_3808_1_439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_102 (ec83087_3808_1_328 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_102 (ec83087_3808_1_84 p) (ec83087_3808_1_328 p L) (ec83087_3808_1_434 p L)

private theorem ec83087_3808_1_440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (ec83087_3808_1_84 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_102) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_102 (ec83087_3808_1_84 p) (ec83087_3808_1_328 p L) (ec83087_3808_1_434 p L)

private theorem ec83087_3808_1_441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (ec83087_3808_1_77 p) ec83087_3808_1_205 → @Eq Real (ec83087_3808_1_77 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec83087_3808_1_17 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_203 ec83087_3808_1_205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_363 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec83087_3808_1_17 p)) (ec83087_3808_1_77 p) ec83087_3808_1_203 ec83087_3808_1_205 (ec83087_3808_1_437 p L)

private theorem ec83087_3808_1_442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) ec83087_3808_1_44 ec83087_3808_1_154 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_84 p) ec83087_3808_1_44) (Nat.add ec83087_3808_1_197 ec83087_3808_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_364 p L (ec83087_3808_1_84 p) ec83087_3808_1_44 ec83087_3808_1_197 ec83087_3808_1_154 (ec83087_3808_1_440 p L)

private theorem ec83087_3808_1_443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (ec83087_3808_1_94 p) ec83087_3808_1_196 → @Eq Real (ec83087_3808_1_94 p) (ec83087_3808_1_84 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_198 ec83087_3808_1_196) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_363 p L (ec83087_3808_1_84 p) (ec83087_3808_1_94 p) ec83087_3808_1_198 ec83087_3808_1_196 (ec83087_3808_1_438 p L)

private theorem ec83087_3808_1_444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_98 (ec83087_3808_1_326 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_98 (ec83087_3808_1_94 p) (ec83087_3808_1_326 p L) (ec83087_3808_1_439 p L)

private theorem ec83087_3808_1_445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (ec83087_3808_1_94 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_98) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_98 (ec83087_3808_1_94 p) (ec83087_3808_1_326 p L) (ec83087_3808_1_439 p L)

private theorem ec83087_3808_1_446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_94 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_98) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_98 (ec83087_3808_1_94 p) (ec83087_3808_1_326 p L) (ec83087_3808_1_439 p L)

private theorem ec83087_3808_1_447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3808_1_173 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_168 p L)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_209 ec83087_3808_1_229) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_421 p L (ec83087_3808_1_379 p L)

private theorem ec83087_3808_1_448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_209 ec83087_3808_1_229) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_447 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule_q842 (ec83087_3808_1_166 p L))

private theorem ec83087_3808_1_449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (ec83087_3808_1_17 p) ec83087_3808_1_201 → @LE.le Real Real.instLE (ec83087_3808_1_94 p) (ec83087_3808_1_17 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_194 ec83087_3808_1_201) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_370 p L (ec83087_3808_1_94 p) (ec83087_3808_1_17 p) ec83087_3808_1_194 ec83087_3808_1_201 (ec83087_3808_1_446 p L)

private theorem ec83087_3808_1_450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) ec83087_3808_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_97) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_97 ec83087_3808_1_13 (ec83087_3808_1_323 p L) (ec83087_3808_1_444 p L)

private theorem ec83087_3808_1_451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3808_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_97) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_97 ec83087_3808_1_13 (ec83087_3808_1_323 p L) (ec83087_3808_1_444 p L)

private theorem ec83087_3808_1_452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_97 (ec83087_3808_1_323 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_97 ec83087_3808_1_13 (ec83087_3808_1_323 p L) (ec83087_3808_1_444 p L)

private theorem ec83087_3808_1_453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 49)) ec83087_3808_1_287) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_287 Bool.false (nat_lit 49) (ec83087_3808_1_448 p L)

private theorem ec83087_3808_1_454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3808_1_13)) (Nat.mul (nat_lit 10) ec83087_3808_1_192) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_365 p L ec83087_3808_1_13 ec83087_3808_1_192 (nat_lit 10) (ec83087_3808_1_451 p L)

private theorem ec83087_3808_1_455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3808_1_13) (Nat.mul (nat_lit 256) ec83087_3808_1_191) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_367 p L ec83087_3808_1_13 ec83087_3808_1_191 (nat_lit 256) (ec83087_3808_1_450 p L)

private theorem ec83087_3808_1_456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3808_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_3808_1_42 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_224 ec83087_3808_1_218) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_402 p L (ec83087_3808_1_398 p L)

private theorem ec83087_3808_1_457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_224 ec83087_3808_1_218) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_456 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_3808_1_20 p) ec83087_3808_1_29 ((by decide +kernel))).2.2.1

private theorem ec83087_3808_1_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (ec83087_3808_1_82 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_95) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_95 (ec83087_3808_1_82 p) (ec83087_3808_1_318 p L) (ec83087_3808_1_452 p L)

private theorem ec83087_3808_1_459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_95 (ec83087_3808_1_318 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_95 (ec83087_3808_1_82 p) (ec83087_3808_1_318 p L) (ec83087_3808_1_452 p L)

private theorem ec83087_3808_1_460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_82 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_95) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_95 (ec83087_3808_1_82 p) (ec83087_3808_1_318 p L) (ec83087_3808_1_452 p L)

private theorem ec83087_3808_1_461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) ec83087_3808_1_16 ec83087_3808_1_186 → @Eq Real ec83087_3808_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3808_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_193 ec83087_3808_1_186) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_363 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3808_1_13) ec83087_3808_1_16 ec83087_3808_1_193 ec83087_3808_1_186 (ec83087_3808_1_454 p L)

private theorem ec83087_3808_1_462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_284 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_289 ec83087_3808_1_284) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L ec83087_3808_1_289 ec83087_3808_1_284 Bool.false Bool.false (ec83087_3808_1_453 p L)

private theorem ec83087_3808_1_463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) ec83087_3808_1_44 ec83087_3808_1_154 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_82 p) ec83087_3808_1_44) (Nat.add ec83087_3808_1_188 ec83087_3808_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_364 p L (ec83087_3808_1_82 p) ec83087_3808_1_44 ec83087_3808_1_188 ec83087_3808_1_154 (ec83087_3808_1_458 p L)

private theorem ec83087_3808_1_464 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 10737188863999)) ec83087_3808_1_288) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_288 Bool.false (nat_lit 10737188863999) (ec83087_3808_1_457 p L)

private theorem ec83087_3808_1_465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (ec83087_3808_1_96 p) ec83087_3808_1_182 → @Eq Real (ec83087_3808_1_96 p) (ec83087_3808_1_82 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_189 ec83087_3808_1_182) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_363 p L (ec83087_3808_1_82 p) (ec83087_3808_1_96 p) ec83087_3808_1_189 ec83087_3808_1_182 (ec83087_3808_1_460 p L)

private theorem ec83087_3808_1_466 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3808_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_86) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_86 ec83087_3808_1_16 (ec83087_3808_1_313 p L) (ec83087_3808_1_459 p L)

private theorem ec83087_3808_1_467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) ec83087_3808_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_86) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_86 ec83087_3808_1_16 (ec83087_3808_1_313 p L) (ec83087_3808_1_459 p L)

private theorem ec83087_3808_1_468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_86 (ec83087_3808_1_313 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_86 ec83087_3808_1_16 (ec83087_3808_1_313 p L) (ec83087_3808_1_459 p L)

private theorem ec83087_3808_1_469 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_292 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_290 ec83087_3808_1_292) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L ec83087_3808_1_290 ec83087_3808_1_292 Bool.false Bool.false (ec83087_3808_1_464 p L)

private theorem ec83087_3808_1_470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_80 (ec83087_3808_1_310 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_80 ec83087_3808_1_18 (ec83087_3808_1_310 p L) (ec83087_3808_1_468 p L)

private theorem ec83087_3808_1_471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) ec83087_3808_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_80) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_80 ec83087_3808_1_18 (ec83087_3808_1_310 p L) (ec83087_3808_1_468 p L)

private theorem ec83087_3808_1_472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3808_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_80) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_80 ec83087_3808_1_18 (ec83087_3808_1_310 p L) (ec83087_3808_1_468 p L)

private theorem ec83087_3808_1_473 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) ec83087_3808_1_117 ec83087_3808_1_177 → @Eq Real ec83087_3808_1_117 ec83087_3808_1_18 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_184 ec83087_3808_1_177) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_363 p L ec83087_3808_1_18 ec83087_3808_1_117 ec83087_3808_1_184 ec83087_3808_1_177 (ec83087_3808_1_472 p L)

private theorem ec83087_3808_1_474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (ec83087_3808_1_96 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_73) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_73 (ec83087_3808_1_96 p) (ec83087_3808_1_306 p L) (ec83087_3808_1_470 p L)

private theorem ec83087_3808_1_475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_73 (ec83087_3808_1_306 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_73 (ec83087_3808_1_96 p) (ec83087_3808_1_306 p L) (ec83087_3808_1_470 p L)

private theorem ec83087_3808_1_476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_96 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_73) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_73 (ec83087_3808_1_96 p) (ec83087_3808_1_306 p L) (ec83087_3808_1_470 p L)

private theorem ec83087_3808_1_477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (ec83087_3808_1_42 p) ec83087_3808_1_221 → @LE.le Real Real.instLE (ec83087_3808_1_96 p) (ec83087_3808_1_42 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_183 ec83087_3808_1_221) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_370 p L (ec83087_3808_1_96 p) (ec83087_3808_1_42 p) ec83087_3808_1_183 ec83087_3808_1_221 (ec83087_3808_1_476 p L)

private theorem ec83087_3808_1_478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (ec83087_3808_1_114 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_66) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_66 (ec83087_3808_1_114 p) (ec83087_3808_1_293 p L) (ec83087_3808_1_475 p L)

private theorem ec83087_3808_1_479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_114 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_66) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_66 (ec83087_3808_1_114 p) (ec83087_3808_1_293 p L) (ec83087_3808_1_475 p L)

private theorem ec83087_3808_1_480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_66 (ec83087_3808_1_293 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_66 (ec83087_3808_1_114 p) (ec83087_3808_1_293 p L) (ec83087_3808_1_475 p L)

private theorem ec83087_3808_1_481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3808_1_76 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) (ec83087_3808_1_17 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_226 ec83087_3808_1_204) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_387 p L (ec83087_3808_1_436 p L)

private theorem ec83087_3808_1_482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_226 ec83087_3808_1_204) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_481 p L (ec83087_3808_1_61 p).2.1

private theorem ec83087_3808_1_483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) ec83087_3808_1_117 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_65) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_65 ec83087_3808_1_117 (ec83087_3808_1_260 p L) (ec83087_3808_1_480 p L)

private theorem ec83087_3808_1_484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3808_1_117) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_65) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_65 ec83087_3808_1_117 (ec83087_3808_1_260 p L) (ec83087_3808_1_480 p L)

private theorem ec83087_3808_1_485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_65 (ec83087_3808_1_260 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_65 ec83087_3808_1_117 (ec83087_3808_1_260 p L) (ec83087_3808_1_480 p L)

private theorem ec83087_3808_1_486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (ec83087_3808_1_179 p L) ec83087_3808_1_207 → @LT.lt Real Real.instLT (ec83087_3808_1_114 p) (ec83087_3808_1_179 p L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_181 ec83087_3808_1_207) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_366 p L (ec83087_3808_1_114 p) (ec83087_3808_1_179 p L) ec83087_3808_1_181 ec83087_3808_1_207 (ec83087_3808_1_479 p L)

private theorem ec83087_3808_1_487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3808_1_93 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_3808_1_38 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_216 ec83087_3808_1_211) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_415 p L (ec83087_3808_1_414 p L)

private theorem ec83087_3808_1_488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_216 ec83087_3808_1_211) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_487 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_3808_1_26 p) ec83087_3808_1_27 ((by decide +kernel))).2.2.1

private theorem ec83087_3808_1_489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 49)) ec83087_3808_1_283) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_283 Bool.false (nat_lit 49) (ec83087_3808_1_482 p L)

private theorem ec83087_3808_1_490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_63 (ec83087_3808_1_248 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_63 ec83087_3808_1_19 (ec83087_3808_1_248 p L) (ec83087_3808_1_485 p L)

private theorem ec83087_3808_1_491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) ec83087_3808_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_63 ec83087_3808_1_19 (ec83087_3808_1_248 p L) (ec83087_3808_1_485 p L)

private theorem ec83087_3808_1_492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3808_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_63 ec83087_3808_1_19 (ec83087_3808_1_248 p L) (ec83087_3808_1_485 p L)

private theorem ec83087_3808_1_493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (ec83087_3808_1_38 p) ec83087_3808_1_214 → @LE.le Real Real.instLE ec83087_3808_1_117 (ec83087_3808_1_38 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_178 ec83087_3808_1_214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_370 p L ec83087_3808_1_117 (ec83087_3808_1_38 p) ec83087_3808_1_178 ec83087_3808_1_214 (ec83087_3808_1_484 p L)

private theorem ec83087_3808_1_494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 7036724093911039999999)) ec83087_3808_1_282) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_282 Bool.false (nat_lit 7036724093911039999999) (ec83087_3808_1_488 p L)

private theorem ec83087_3808_1_495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_56 (ec83087_3808_1_222 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_56 (ec83087_3808_1_104 p) (ec83087_3808_1_222 p L) (ec83087_3808_1_490 p L)

private theorem ec83087_3808_1_496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (ec83087_3808_1_104 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_56) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_56 (ec83087_3808_1_104 p) (ec83087_3808_1_222 p L) (ec83087_3808_1_490 p L)

private theorem ec83087_3808_1_497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_104 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_56) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_56 (ec83087_3808_1_104 p) (ec83087_3808_1_222 p L) (ec83087_3808_1_490 p L)

private theorem ec83087_3808_1_498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec83087_3808_1_15) ec83087_3808_1_171 → @Eq Real ec83087_3808_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec83087_3808_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_175 ec83087_3808_1_171) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_369 p L ec83087_3808_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec83087_3808_1_15) ec83087_3808_1_175 ec83087_3808_1_171 (ec83087_3808_1_492 p L)

private theorem ec83087_3808_1_499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_52 (ec83087_3808_1_199 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_52 ec83087_3808_1_15 (ec83087_3808_1_199 p L) (ec83087_3808_1_495 p L)

private theorem ec83087_3808_1_500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3808_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_52) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_52 ec83087_3808_1_15 (ec83087_3808_1_199 p L) (ec83087_3808_1_495 p L)

private theorem ec83087_3808_1_501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) ec83087_3808_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_52) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_52 ec83087_3808_1_15 (ec83087_3808_1_199 p L) (ec83087_3808_1_495 p L)

private theorem ec83087_3808_1_502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_104 p))) ec83087_3808_1_169 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_368 p L (ec83087_3808_1_104 p) ec83087_3808_1_169 (ec83087_3808_1_496 p L)

private theorem ec83087_3808_1_503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_38 p) ec83087_3808_1_19) ec83087_3808_1_264 → @Eq Real (ec83087_3808_1_104 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_38 p) ec83087_3808_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_172 ec83087_3808_1_264) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_369 p L (ec83087_3808_1_104 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_38 p) ec83087_3808_1_19) ec83087_3808_1_172 ec83087_3808_1_264 (ec83087_3808_1_497 p L)

private theorem ec83087_3808_1_504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec83087_3808_1_15) (Nat.mul (nat_lit 3) ec83087_3808_1_167) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_367 p L ec83087_3808_1_15 ec83087_3808_1_167 (nat_lit 3) (ec83087_3808_1_501 p L)

private theorem ec83087_3808_1_505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3808_1_15)) (Nat.mul (nat_lit 10) ec83087_3808_1_165) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_365 p L ec83087_3808_1_15 ec83087_3808_1_165 (nat_lit 10) (ec83087_3808_1_500 p L)

private theorem ec83087_3808_1_506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_40 (ec83087_3808_1_127 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_40 (ec83087_3808_1_113 p) (ec83087_3808_1_127 L) (ec83087_3808_1_499 p L)

private theorem ec83087_3808_1_507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_113 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_40) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_40 (ec83087_3808_1_113 p) (ec83087_3808_1_127 L) (ec83087_3808_1_499 p L)

private theorem ec83087_3808_1_508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (ec83087_3808_1_113 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_40) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_40 (ec83087_3808_1_113 p) (ec83087_3808_1_127 L) (ec83087_3808_1_499 p L)

private theorem ec83087_3808_1_509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (ec83087_3808_1_113 p) ec83087_3808_1_160 → @Eq Real (ec83087_3808_1_113 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_104 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_169 ec83087_3808_1_160) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_363 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_104 p)) (ec83087_3808_1_113 p) ec83087_3808_1_169 ec83087_3808_1_160 (ec83087_3808_1_502 p L)

private theorem ec83087_3808_1_510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) ec83087_3808_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_28) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_28 ec83087_3808_1_79 (ec83087_3808_1_69 L) (ec83087_3808_1_506 p L)

private theorem ec83087_3808_1_511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3808_1_79) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_28) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_28 ec83087_3808_1_79 (ec83087_3808_1_69 L) (ec83087_3808_1_506 p L)

private theorem ec83087_3808_1_512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_28 (ec83087_3808_1_69 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_28 ec83087_3808_1_79 (ec83087_3808_1_69 L) (ec83087_3808_1_506 p L)

private theorem ec83087_3808_1_513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3808_1_16) ec83087_3808_1_187 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3808_1_31 ec83087_3808_1_16)) (Nat.add ec83087_3808_1_170 ec83087_3808_1_187) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_362 p L ec83087_3808_1_31 ec83087_3808_1_16 ec83087_3808_1_170 ec83087_3808_1_187 (ec83087_3808_1_505 p L)

private theorem ec83087_3808_1_514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3808_1_179 p L) (ec83087_3808_1_173 p L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_208 ec83087_3808_1_210) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_425 p L (ec83087_3808_1_419 p L)

private theorem ec83087_3808_1_515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_208 ec83087_3808_1_210) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_514 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_3808_1_173 p L)).2

private theorem ec83087_3808_1_516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_11 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 ec83087_3808_1_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L ec83087_3808_1_1 (ec83087_3808_1_11 L) ec83087_3808_1_55 (ec83087_3808_1_512 p L)

private theorem ec83087_3808_1_517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (ec83087_3808_1_11 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 ec83087_3808_1_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L ec83087_3808_1_1 (ec83087_3808_1_11 L) ec83087_3808_1_55 (ec83087_3808_1_512 p L)

private theorem ec83087_3808_1_518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) ec83087_3808_1_1 ec83087_3808_1_55 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_357 p L ec83087_3808_1_1 (ec83087_3808_1_11 L) ec83087_3808_1_55 (ec83087_3808_1_512 p L)

private theorem ec83087_3808_1_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_3808_1_79) (Nat.mul (nat_lit 100) ec83087_3808_1_157) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_367 p L ec83087_3808_1_79 ec83087_3808_1_157 (nat_lit 100) (ec83087_3808_1_510 p L)

private theorem ec83087_3808_1_520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3808_1_79)) (Nat.mul (nat_lit 594) ec83087_3808_1_158) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_365 p L ec83087_3808_1_79 ec83087_3808_1_158 (nat_lit 594) (ec83087_3808_1_511 p L)

private theorem ec83087_3808_1_521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) ec83087_3808_1_15 ec83087_3808_1_167 → @Eq Real ec83087_3808_1_15 ec83087_3808_1_79 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_158 ec83087_3808_1_167) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_363 p L ec83087_3808_1_79 ec83087_3808_1_15 ec83087_3808_1_158 ec83087_3808_1_167 (ec83087_3808_1_511 p L)

private theorem ec83087_3808_1_522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 49)) ec83087_3808_1_279) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_279 Bool.false (nat_lit 49) (ec83087_3808_1_515 p L)

private theorem ec83087_3808_1_523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3808_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_142 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_358 p L (nat_lit 1) ec83087_3808_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676510215881857130049127348)) (ec83087_3808_1_518 p L)

private theorem ec83087_3808_1_524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L)) ec83087_3808_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_142 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_356 p L (nat_lit 1) ec83087_3808_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676510215881857130049127348)) (ec83087_3808_1_518 p L)

private theorem ec83087_3808_1_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_113 p)) ec83087_3808_1_161 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_11 L) (ec83087_3808_1_113 p))) (Nat.add ec83087_3808_1_153 ec83087_3808_1_161) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_362 p L (ec83087_3808_1_11 L) (ec83087_3808_1_113 p) ec83087_3808_1_153 ec83087_3808_1_161 (ec83087_3808_1_516 p L)

private theorem ec83087_3808_1_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3808_1_13) ec83087_3808_1_195 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3808_1_79) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3808_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_163 ec83087_3808_1_195) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_370 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3808_1_79) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3808_1_13) ec83087_3808_1_163 ec83087_3808_1_195 (ec83087_3808_1_520 p L)

private theorem ec83087_3808_1_527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_285 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_280 ec83087_3808_1_285) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L ec83087_3808_1_280 ec83087_3808_1_285 Bool.false Bool.false (ec83087_3808_1_522 p L)

private theorem ec83087_3808_1_528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_3808_1_35)) (Nat.mul (nat_lit 69) ec83087_3808_1_150) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_365 p L ec83087_3808_1_35 ec83087_3808_1_150 (nat_lit 69) (ec83087_3808_1_523 p L)

private theorem ec83087_3808_1_529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_3808_1_35) (Nat.mul (nat_lit 1048576) ec83087_3808_1_149) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_367 p L ec83087_3808_1_35 ec83087_3808_1_149 (nat_lit 1048576) (ec83087_3808_1_524 p L)

private theorem ec83087_3808_1_530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3808_1_35 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add (nat_lit 0) ec83087_3808_1_149) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_366 p L OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3808_1_35 (nat_lit 0) ec83087_3808_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_3808_1_360 p L)) (ec83087_3808_1_524 p L)

private theorem ec83087_3808_1_531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add (nat_lit 0) ec83087_3808_1_149) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_530 p L OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec83087_3808_1_532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_3808_1_79) ec83087_3808_1_164 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_3808_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_3808_1_79) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_155 ec83087_3808_1_164) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_366 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_3808_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_3808_1_79) ec83087_3808_1_155 ec83087_3808_1_164 (ec83087_3808_1_528 p L)

private theorem ec83087_3808_1_533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3808_1_114 p) (ec83087_3808_1_91 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_223 ec83087_3808_1_180) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_392 p L (ec83087_3808_1_478 p L)

private theorem ec83087_3808_1_534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_223 ec83087_3808_1_180) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_533 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec83087_3808_1_110 p) (ec83087_3808_1_81 p) (ec83087_3808_1_202 p))

private theorem ec83087_3808_1_535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 48251146958218108271034111)) ec83087_3808_1_152) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_152 Bool.true (nat_lit 48251146958218108271034111) (ec83087_3808_1_531 p L)

private theorem ec83087_3808_1_536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (ec83087_3808_1_96 p) (ec83087_3808_1_42 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_183 ec83087_3808_1_221) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_477 p L (ec83087_3808_1_393 p L)

private theorem ec83087_3808_1_537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_183 ec83087_3808_1_221) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_536 p L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_3808_1_88 p) (ec83087_3808_1_20 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1 (ec83087_3808_1_89 p).1)

private theorem ec83087_3808_1_538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 49)) ec83087_3808_1_274) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_274 Bool.false (nat_lit 49) (ec83087_3808_1_534 p L)

private theorem ec83087_3808_1_539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_238 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_159 ec83087_3808_1_238) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L ec83087_3808_1_159 ec83087_3808_1_238 Bool.true Bool.true (ec83087_3808_1_535 p L)

private theorem ec83087_3808_1_540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 107371888639999999)) ec83087_3808_1_273) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_273 Bool.false (nat_lit 107371888639999999) (ec83087_3808_1_537 p L)

private theorem ec83087_3808_1_541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3808_1_77 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec83087_3808_1_17 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_203 ec83087_3808_1_205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_441 p L (ec83087_3808_1_429 p L)

private theorem ec83087_3808_1_542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_203 ec83087_3808_1_205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_541 p L (ec83087_3808_1_62 p).2.1

private theorem ec83087_3808_1_543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_272 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_275 ec83087_3808_1_272) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L ec83087_3808_1_275 ec83087_3808_1_272 Bool.false Bool.false (ec83087_3808_1_540 p L)

private theorem ec83087_3808_1_544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 1638399)) ec83087_3808_1_277) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_277 Bool.false (nat_lit 1638399) (ec83087_3808_1_542 p L)

private theorem ec83087_3808_1_545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_122 p L) ec83087_3808_1_44) (Nat.add ec83087_3808_1_231 ec83087_3808_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_377 p L (ec83087_3808_1_529 p L)

private theorem ec83087_3808_1_546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_276 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_278 ec83087_3808_1_276) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L ec83087_3808_1_278 ec83087_3808_1_276 Bool.false Bool.false (ec83087_3808_1_544 p L)

private theorem ec83087_3808_1_547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (ec83087_3808_1_94 p) (ec83087_3808_1_17 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_194 ec83087_3808_1_201) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_449 p L (ec83087_3808_1_433 p L)

private theorem ec83087_3808_1_548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_194 ec83087_3808_1_201) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_547 p L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_3808_1_87 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_3808_1_12 p) (ec83087_3808_1_90 p))

private theorem ec83087_3808_1_549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE ec83087_3808_1_117 (ec83087_3808_1_38 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_178 ec83087_3808_1_214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_493 p L (ec83087_3808_1_404 p L)

private theorem ec83087_3808_1_550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 163836499)) ec83087_3808_1_270) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_270 Bool.false (nat_lit 163836499) (ec83087_3808_1_548 p L)

private theorem ec83087_3808_1_551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3808_1_94 p) (ec83087_3808_1_84 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_198 ec83087_3808_1_196) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_443 p L (ec83087_3808_1_445 p L)

private theorem ec83087_3808_1_552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_198 ec83087_3808_1_196) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_551 p L (ec83087_3808_1_85 p).2

private theorem ec83087_3808_1_553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_178 ec83087_3808_1_214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_549 p L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec83087_3808_1_112 (ec83087_3808_1_26 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec83087_3808_1_352)

private theorem ec83087_3808_1_554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_38 p) ec83087_3808_1_19) (Nat.add ec83087_3808_1_214 ec83087_3808_1_174) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_410 p L (ec83087_3808_1_491 p L)

private theorem ec83087_3808_1_555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 163836499)) ec83087_3808_1_268) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_268 Bool.false (nat_lit 163836499) (ec83087_3808_1_552 p L)

private theorem ec83087_3808_1_556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 2111017228173311998361599)) ec83087_3808_1_266) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_266 Bool.false (nat_lit 2111017228173311998361599) (ec83087_3808_1_553 p L)

private theorem ec83087_3808_1_557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_290 ec83087_3808_1_292) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_469 p L (ec83087_3808_1_431 p L)

private theorem ec83087_3808_1_558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3808_1_124 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_122 p L) ec83087_3808_1_44) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_235 ec83087_3808_1_267) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_366 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3808_1_124 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_122 p L) ec83087_3808_1_44) ec83087_3808_1_235 ec83087_3808_1_267 (ec83087_3808_1_365 p L (ec83087_3808_1_124 p L) ec83087_3808_1_234 (nat_lit 65536) (ec83087_3808_1_358 p L ec83087_3808_1_141 (ec83087_3808_1_124 p L) (ec83087_3808_1_351 p L) (ec83087_3808_1_359 p L))) (ec83087_3808_1_545 p L)

private theorem ec83087_3808_1_559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LT.lt Real Real.instLT (ec83087_3808_1_114 p) (ec83087_3808_1_179 p L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_181 ec83087_3808_1_207) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_486 p L (ec83087_3808_1_422 p L)

private theorem ec83087_3808_1_560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_235 ec83087_3808_1_267) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3808_1_558 p L ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_3808_1_122 p L)).2.1 ((ec83087_3808_1_119 p L).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_3808_1_75 p) L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_3808_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 50))).1 hL) ((ec83087_3808_1_107 p).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 36) ec83087_3808_1_23 (ec83087_3808_1_126 p) ec83087_3808_1_103 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_3808_1_101 p) (nat_lit 0) ec83087_3808_1_47 (ec83087_3808_1_138 p) (ec83087_3808_1_247 p) (nat_lit 0) ((by decide +kernel)) Bool.false (ec83087_3808_1_190 p Bool.false Bool.false (ec83087_3808_1_151 p Bool.false (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_3808_1_132 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_3808_1_26 p) (nat_lit 0) ec83087_3808_1_41 (ec83087_3808_1_137 p) (ec83087_3808_1_286 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.s p)).1)) (ec83087_3808_1_331 p))))))

private theorem ec83087_3808_1_561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 24)) ec83087_3808_1_307) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3808_1_361 p L ec83087_3808_1_307 Bool.true (nat_lit 24) (ec83087_3808_1_560 p L hL)

private theorem ec83087_3808_1_562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_301 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_308 ec83087_3808_1_301) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3808_1_371 p L ec83087_3808_1_308 ec83087_3808_1_301 Bool.true Bool.false (ec83087_3808_1_561 p L hL)

private theorem ec83087_3808_1_563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real ec83087_3808_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3808_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_193 ec83087_3808_1_186) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_461 p L (ec83087_3808_1_467 p L)

private theorem ec83087_3808_1_564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_193 ec83087_3808_1_186) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_563 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec83087_3808_1_565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 2111017228173311998361599)) ec83087_3808_1_261) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_261 Bool.false (nat_lit 2111017228173311998361599) (ec83087_3808_1_564 p L)

private theorem ec83087_3808_1_566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3808_1_96 p) (ec83087_3808_1_82 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_189 ec83087_3808_1_182) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_465 p L (ec83087_3808_1_474 p L)

private theorem ec83087_3808_1_567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_189 ec83087_3808_1_182) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_566 p L (ec83087_3808_1_89 p).2

private theorem ec83087_3808_1_568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 107371888639999999)) ec83087_3808_1_257) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_257 Bool.false (nat_lit 107371888639999999) (ec83087_3808_1_567 p L)

private theorem ec83087_3808_1_569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (ec83087_3808_1_77 p) (ec83087_3808_1_11 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_206 ec83087_3808_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_432 p L (ec83087_3808_1_517 p L)

private theorem ec83087_3808_1_570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_206 ec83087_3808_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3808_1_569 p L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_3808_1_75 p) L hL (ec83087_3808_1_162 p))

private theorem ec83087_3808_1_571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_271 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_258 ec83087_3808_1_271) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L ec83087_3808_1_258 ec83087_3808_1_271 Bool.false Bool.false (ec83087_3808_1_568 p L)

private theorem ec83087_3808_1_572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_289 ec83087_3808_1_284) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_462 p L (ec83087_3808_1_489 p L)

private theorem ec83087_3808_1_573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 1638399)) ec83087_3808_1_253) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3808_1_361 p L ec83087_3808_1_253 Bool.false (nat_lit 1638399) (ec83087_3808_1_570 p L hL)

private theorem ec83087_3808_1_574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_314 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_322 ec83087_3808_1_314) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L ec83087_3808_1_322 ec83087_3808_1_314 Bool.false Bool.false (ec83087_3808_1_572 p L)

private theorem ec83087_3808_1_575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real ec83087_3808_1_117 ec83087_3808_1_18 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_184 ec83087_3808_1_177) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_473 p L (ec83087_3808_1_483 p L)

private theorem ec83087_3808_1_576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_184 ec83087_3808_1_177) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_575 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec83087_3808_1_112 Bool.false (nat_lit 10000000000) (nat_lit 1) ec83087_3808_1_99)

private theorem ec83087_3808_1_577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 2111017228173311998361599)) ec83087_3808_1_251) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_251 Bool.false (nat_lit 2111017228173311998361599) (ec83087_3808_1_576 p L)

private theorem ec83087_3808_1_578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_84 p) ec83087_3808_1_44) (Nat.add ec83087_3808_1_197 ec83087_3808_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_442 p L (ec83087_3808_1_529 p L)

private theorem ec83087_3808_1_579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3808_1_31 ec83087_3808_1_16)) (Nat.add ec83087_3808_1_170 ec83087_3808_1_187) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_513 p L (ec83087_3808_1_466 p L)

private theorem ec83087_3808_1_580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3808_1_79) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3808_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_163 ec83087_3808_1_195) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_526 p L (ec83087_3808_1_455 p L)

private theorem ec83087_3808_1_581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_163 ec83087_3808_1_195) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_580 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec83087_3808_1_582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) ec83087_3808_1_18 ec83087_3808_1_185 → @Eq Real ec83087_3808_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3808_1_31 ec83087_3808_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_249 ec83087_3808_1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_363 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3808_1_31 ec83087_3808_1_16) ec83087_3808_1_18 ec83087_3808_1_249 ec83087_3808_1_185 (ec83087_3808_1_579 p L)

private theorem ec83087_3808_1_583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 82461610475519999935999)) ec83087_3808_1_252) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_252 Bool.false (nat_lit 82461610475519999935999) (ec83087_3808_1_581 p L)

private theorem ec83087_3808_1_584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_82 p) ec83087_3808_1_44) (Nat.add ec83087_3808_1_188 ec83087_3808_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_463 p L (ec83087_3808_1_529 p L)

private theorem ec83087_3808_1_585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_269 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_255 ec83087_3808_1_269) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L ec83087_3808_1_255 ec83087_3808_1_269 Bool.false Bool.false (ec83087_3808_1_583 p L)

private theorem ec83087_3808_1_586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real ec83087_3808_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec83087_3808_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_175 ec83087_3808_1_171) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_498 p L (ec83087_3808_1_504 p L)

private theorem ec83087_3808_1_587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_175 ec83087_3808_1_171) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_586 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 8) (nat_lit 3) (nat_lit 2) ((by decide +kernel)))

private theorem ec83087_3808_1_588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 1638399)) ec83087_3808_1_243) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_243 Bool.false (nat_lit 1638399) (ec83087_3808_1_587 p L)

private theorem ec83087_3808_1_589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3808_1_113 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3808_1_104 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_169 ec83087_3808_1_160) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_509 p L (ec83087_3808_1_508 p L)

private theorem ec83087_3808_1_590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_169 ec83087_3808_1_160) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_589 p L (ec83087_3808_1_106 p).1

private theorem ec83087_3808_1_591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_254 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_244 ec83087_3808_1_254) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L ec83087_3808_1_244 ec83087_3808_1_254 Bool.false Bool.false (ec83087_3808_1_588 p L)

private theorem ec83087_3808_1_592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_280 ec83087_3808_1_285) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_527 p L (ec83087_3808_1_494 p L)

private theorem ec83087_3808_1_593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real ec83087_3808_1_15 ec83087_3808_1_79 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_158 ec83087_3808_1_167) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_521 p L (ec83087_3808_1_501 p L)

private theorem ec83087_3808_1_594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_158 ec83087_3808_1_167) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_593 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec83087_3808_1_595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 1638399)) ec83087_3808_1_241) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_241 Bool.false (nat_lit 1638399) (ec83087_3808_1_590 p L)

private theorem ec83087_3808_1_596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 21110172281733119978700799)) ec83087_3808_1_239) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_239 Bool.false (nat_lit 21110172281733119978700799) (ec83087_3808_1_594 p L)

private theorem ec83087_3808_1_597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_324 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_319 ec83087_3808_1_324) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L ec83087_3808_1_319 ec83087_3808_1_324 Bool.false Bool.false (ec83087_3808_1_592 p L)

private theorem ec83087_3808_1_598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_11 L) (ec83087_3808_1_113 p))) (Nat.add ec83087_3808_1_153 ec83087_3808_1_161) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_525 p L (ec83087_3808_1_507 p L)

private theorem ec83087_3808_1_599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_309 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_240 ec83087_3808_1_309) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L ec83087_3808_1_240 ec83087_3808_1_309 Bool.false Bool.false (ec83087_3808_1_596 p L)

private theorem ec83087_3808_1_600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3808_1_360 p L) (ec83087_3808_1_124 p L) ec83087_3808_1_233 → @Eq Real (ec83087_3808_1_124 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_11 L) (ec83087_3808_1_113 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_236 ec83087_3808_1_233) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_363 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_11 L) (ec83087_3808_1_113 p)) (ec83087_3808_1_124 p L) ec83087_3808_1_236 ec83087_3808_1_233 (ec83087_3808_1_598 p L)

private theorem ec83087_3808_1_601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3808_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_84 p) ec83087_3808_1_44) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_219 ec83087_3808_1_250) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_408 p L (ec83087_3808_1_578 p L)

private theorem ec83087_3808_1_602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_219 ec83087_3808_1_250) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_601 p L ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_3808_1_84 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_3808_1_20 p) ec83087_3808_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1)

private theorem ec83087_3808_1_603 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_3808_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_3808_1_79) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_155 ec83087_3808_1_164) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_532 p L (ec83087_3808_1_519 p L)

private theorem ec83087_3808_1_604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_155 ec83087_3808_1_164) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_603 p L OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec83087_3808_1_605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3808_1_124 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_11 L) (ec83087_3808_1_113 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_236 ec83087_3808_1_233) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_600 p L (ec83087_3808_1_356 p L ec83087_3808_1_141 (ec83087_3808_1_124 p L) (ec83087_3808_1_351 p L) (ec83087_3808_1_359 p L))

private theorem ec83087_3808_1_606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 163836499)) ec83087_3808_1_304) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_304 Bool.true (nat_lit 163836499) (ec83087_3808_1_602 p L)

private theorem ec83087_3808_1_607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 700923689041919999406847)) ec83087_3808_1_237) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_237 Bool.true (nat_lit 700923689041919999406847) (ec83087_3808_1_604 p L)

private theorem ec83087_3808_1_608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_236 ec83087_3808_1_233) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3808_1_605 p L ((ec83087_3808_1_119 p L).2.2.2.2.2.2.1 ((ec83087_3808_1_116 p L).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_3808_1_75 p) L (ec83087_3808_1_162 p) hL) ((ec83087_3808_1_107 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 36) ec83087_3808_1_23 (ec83087_3808_1_126 p) ec83087_3808_1_103 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_3808_1_101 p) (nat_lit 0) ec83087_3808_1_47 (ec83087_3808_1_138 p) (ec83087_3808_1_247 p) (nat_lit 0) ((by decide +kernel)) (ec83087_3808_1_190 p Bool.true Bool.false (ec83087_3808_1_151 p Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_3808_1_132 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_3808_1_26 p) (nat_lit 0) ec83087_3808_1_41 (ec83087_3808_1_137 p) (ec83087_3808_1_286 p) (ec83087_3808_1_354 p))) (ec83087_3808_1_331 p))))))

private theorem ec83087_3808_1_609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 1638399)) ec83087_3808_1_299) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3808_1_361 p L ec83087_3808_1_299 Bool.false (nat_lit 1638399) (ec83087_3808_1_608 p L hL)

private theorem ec83087_3808_1_610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3808_1_104 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_38 p) ec83087_3808_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_172 ec83087_3808_1_264) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_503 p L (ec83087_3808_1_554 p L)

private theorem ec83087_3808_1_611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_172 ec83087_3808_1_264) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_610 p L ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec83087_3808_1_101 p) (ec83087_3808_1_26 p) Bool.false (nat_lit 8) (nat_lit 1) (ec83087_3808_1_100 p) ((by decide +kernel))).1 (ec83087_3808_1_354 p))

private theorem ec83087_3808_1_612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3808_1_93 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3808_1_82 p) ec83087_3808_1_44) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_215 ec83087_3808_1_245) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_420 p L (ec83087_3808_1_584 p L)

private theorem ec83087_3808_1_613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_215 ec83087_3808_1_245) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_612 p L ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_3808_1_82 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_3808_1_26 p) ec83087_3808_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)

private theorem ec83087_3808_1_614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 1638399)) ec83087_3808_1_298) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_298 Bool.false (nat_lit 1638399) (ec83087_3808_1_611 p L)

private theorem ec83087_3808_1_615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 107371888639999999)) ec83087_3808_1_302) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_302 Bool.true (nat_lit 107371888639999999) (ec83087_3808_1_613 p L)

private theorem ec83087_3808_1_616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_256 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_300 ec83087_3808_1_256) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L ec83087_3808_1_300 ec83087_3808_1_256 Bool.false Bool.false (ec83087_3808_1_614 p L)

private theorem ec83087_3808_1_617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_305 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_303 ec83087_3808_1_305) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L ec83087_3808_1_303 ec83087_3808_1_305 Bool.true Bool.true (ec83087_3808_1_615 p L)

private theorem ec83087_3808_1_618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_278 ec83087_3808_1_276) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_546 p L (ec83087_3808_1_538 p L)

private theorem ec83087_3808_1_619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_295 ec83087_3808_1_242) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_411 p L (ec83087_3808_1_595 p L)

private theorem ec83087_3808_1_620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_275 ec83087_3808_1_272) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_543 p L (ec83087_3808_1_550 p L)

private theorem ec83087_3808_1_621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_327 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_315 ec83087_3808_1_327) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L ec83087_3808_1_315 ec83087_3808_1_327 Bool.false Bool.true (ec83087_3808_1_620 p L)

private theorem ec83087_3808_1_622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real ec83087_3808_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3808_1_31 ec83087_3808_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_249 ec83087_3808_1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_582 p L (ec83087_3808_1_471 p L)

private theorem ec83087_3808_1_623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_249 ec83087_3808_1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_622 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec83087_3808_1_624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.mul (Nat.succ (nat_lit 2111017228173311998361599)) ec83087_3808_1_296) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_361 p L ec83087_3808_1_296 Bool.false (nat_lit 2111017228173311998361599) (ec83087_3808_1_623 p L)

private theorem ec83087_3808_1_625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_263 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_297 ec83087_3808_1_263) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L ec83087_3808_1_297 ec83087_3808_1_263 Bool.false Bool.false (ec83087_3808_1_624 p L)

private theorem ec83087_3808_1_626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_258 ec83087_3808_1_271) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_571 p L (ec83087_3808_1_555 p L)

private theorem ec83087_3808_1_627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_317 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_312 ec83087_3808_1_317) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L ec83087_3808_1_312 ec83087_3808_1_317 Bool.false Bool.false (ec83087_3808_1_626 p L)

private theorem ec83087_3808_1_628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_255 ec83087_3808_1_269) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_585 p L (ec83087_3808_1_556 p L)

private theorem ec83087_3808_1_629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_159 ec83087_3808_1_238) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_539 p L (ec83087_3808_1_607 p L)

private theorem ec83087_3808_1_630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_319 ec83087_3808_1_324) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_597 p L (ec83087_3808_1_557 p L)

private theorem ec83087_3808_1_631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_337 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_338 ec83087_3808_1_337) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L ec83087_3808_1_338 ec83087_3808_1_337 Bool.false Bool.false (ec83087_3808_1_630 p L)

private theorem ec83087_3808_1_632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_244 ec83087_3808_1_254) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_591 p L (ec83087_3808_1_577 p L)

private theorem ec83087_3808_1_633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_308 ec83087_3808_1_301) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3808_1_562 p L hL (ec83087_3808_1_609 p L hL)

private theorem ec83087_3808_1_634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_300 ec83087_3808_1_256) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3808_1_616 p L (ec83087_3808_1_573 p L hL)

private theorem ec83087_3808_1_635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_329 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_320 ec83087_3808_1_329) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3808_1_371 p L ec83087_3808_1_320 ec83087_3808_1_329 Bool.false Bool.true (ec83087_3808_1_634 p L hL)

private theorem ec83087_3808_1_636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_322 ec83087_3808_1_314) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_574 p L (ec83087_3808_1_619 p L)

private theorem ec83087_3808_1_637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_297 ec83087_3808_1_263) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_625 p L (ec83087_3808_1_565 p L)

private theorem ec83087_3808_1_638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_311 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_321 ec83087_3808_1_311) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L ec83087_3808_1_321 ec83087_3808_1_311 Bool.false Bool.false (ec83087_3808_1_637 p L)

private theorem ec83087_3808_1_639 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_303 ec83087_3808_1_305) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_617 p L (ec83087_3808_1_606 p L)

private theorem ec83087_3808_1_640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_312 ec83087_3808_1_317) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_627 p L (ec83087_3808_1_618 p L)

private theorem ec83087_3808_1_641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_240 ec83087_3808_1_309) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_599 p L (ec83087_3808_1_632 p L)

private theorem ec83087_3808_1_642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_335 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_325 ec83087_3808_1_335) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L ec83087_3808_1_325 ec83087_3808_1_335 Bool.false Bool.false (ec83087_3808_1_641 p L)

private theorem ec83087_3808_1_643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_315 ec83087_3808_1_327) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_621 p L (ec83087_3808_1_639 p L)

private theorem ec83087_3808_1_644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_342 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_339 ec83087_3808_1_342) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L ec83087_3808_1_339 ec83087_3808_1_342 Bool.true Bool.true (ec83087_3808_1_643 p L)

private theorem ec83087_3808_1_645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_321 ec83087_3808_1_311) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_638 p L (ec83087_3808_1_628 p L)

private theorem ec83087_3808_1_646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_338 ec83087_3808_1_337) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_631 p L (ec83087_3808_1_636 p L)

private theorem ec83087_3808_1_647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_320 ec83087_3808_1_329) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3808_1_635 p L hL (ec83087_3808_1_633 p L hL)

private theorem ec83087_3808_1_648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_325 ec83087_3808_1_335) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_642 p L (ec83087_3808_1_645 p L)

private theorem ec83087_3808_1_649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) ec83087_3808_1_372 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_347 ec83087_3808_1_372) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L ec83087_3808_1_347 ec83087_3808_1_372 Bool.false Bool.true (ec83087_3808_1_648 p L)

private theorem ec83087_3808_1_650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_339 ec83087_3808_1_342) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3808_1_644 p L (ec83087_3808_1_647 p L hL)

private theorem ec83087_3808_1_651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add ec83087_3808_1_347 ec83087_3808_1_372) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3808_1_649 p L (ec83087_3808_1_650 p L hL)

private theorem ec83087_3808_1_653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3808_1_360 p L) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3808_1_371 p L

private theorem ec83087_3808_1_654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → Not (@LE.le Real Real.instLE (ec83087_3808_1_176 p L) (ec83087_3808_1_109 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (h : Not (@LE.le Real Real.instLE (ec83087_3808_1_176 p L) (ec83087_3808_1_109 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 676510215881857130049127348) ec83087_3808_1_142 (ec83087_3808_1_353 p L) (Nat.add ec83087_3808_1_373 ec83087_3808_1_374) (ec83087_3808_1_653 p L ec83087_3808_1_373 ec83087_3808_1_374 Bool.true Bool.true (ec83087_3808_1_653 p L ec83087_3808_1_345 ec83087_3808_1_355 Bool.true Bool.false (ec83087_3808_1_653 p L ec83087_3808_1_316 ec83087_3808_1_334 Bool.true Bool.false (ec83087_3808_1_653 p L ec83087_3808_1_265 ec83087_3808_1_281 Bool.true Bool.true (ec83087_3808_1_361 p L ec83087_3808_1_262 Bool.true (nat_lit 49) (ec83087_3808_1_559 p L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec83087_3808_1_110 p) (ec83087_3808_1_652 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec83087_3808_1_652 p L) (ec83087_3808_1_109 p) h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_3808_1_81 p) (ec83087_3808_1_110 p) ((ec83087_3808_1_78 p).2.1 ((ec83087_3808_1_61 p).1 (ec83087_3808_1_139 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_3808_1_110 p) (ec83087_3808_1_81 p) (ec83087_3808_1_202 p)))))) (ec83087_3808_1_629 p L)) (ec83087_3808_1_640 p L)) (ec83087_3808_1_646 p L)) (ec83087_3808_1_651 p L hL)) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma stable_q842_oai (hL : p.X ^ 100 ≤ L) {z : G p.s ℤ} (hz : Tiny W z) :
    Match Box.val (fun i : Box p.s L => i.val * z) ε := by
  refine match_mono (Box.match_right_q842 (scales hL) ?_).symm ?_
  · refine bound_dil_sub_q842 fun r => (hz r.i r.j).trans (Real.exp_le_exp.mpr ?_)
    exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec83087_3744_1_266 p) (ec83087_3744_1_533 p L r)) (ec83087_3744_1_1139_q842 p L hL r))
  · exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec83087_3808_1_176 p L) (ec83087_3808_1_109 p)) (ec83087_3808_1_654 p L hL))

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.stable_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.stable_q842_oai
