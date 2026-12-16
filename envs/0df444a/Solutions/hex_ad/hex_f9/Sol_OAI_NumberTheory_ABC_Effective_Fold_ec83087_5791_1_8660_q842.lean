-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8660_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:53:15.167473+00:00
-- url     : https://prove2.me/submissions/0262ba32-f449-4229-b943-5bb747d3fa63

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
import Definitions.hex_18.hex_73.Def_OAIQ842AE015
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_fa.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_q842
import Theorems.hex_d0.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_1f.hex_24.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_q842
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
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_85.hex_e0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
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
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_CongruenceBridge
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

variable {P : PacketSys (G p.s ℤ)}
  (hL : p.X ^ 100 ≤ L) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
  (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν)

include hL hm fit

omit fit hm hL in
private theorem ec83087_4450_1_155 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_73 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LE.le Real Real.instLE (ec83087_4450_1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_4450_1_73 p)

omit fit hm hL in
private theorem ec83087_4450_1_373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) ec83087_4450_1_62)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) ec83087_4450_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_4450_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_73 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LE.le Real Real.instLE (ec83087_4450_1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) ec83087_4450_1_62) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_155 p ec83087_4450_1_62 ((by decide +kernel))).2

omit fit hm hL in
private theorem ec83087_4450_1_498 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec83087_4450_1_402 ec83087_4450_1_70) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec83087_4450_1_70) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec83087_4450_1_70) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec83087_4450_1_402 ec83087_4450_1_70 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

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
private theorem ec83087_4450_1_964 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641 ec83087_4450_1_18 ec83087_4450_1_259 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641 ec83087_4450_1_18 ec83087_4450_1_537 ec83087_4450_1_259 ec83087_4450_1_697

omit fit hm hL in
private theorem ec83087_4450_1_1172 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_537 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641 (Nat.add ec83087_4450_1_310 ec83087_4450_1_411) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_537 (nat_lit 0) (ec83087_4450_1_95 ec83087_4450_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_4450_1_703) (ec83087_4450_1_701 ec83087_4450_1_18 ec83087_4450_1_537 ec83087_4450_1_259 ec83087_4450_1_697) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_4450_1_703 ec83087_4450_1_310 ec83087_4450_1_411 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_4450_1_703 ec83087_4450_1_227 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_4450_1_703 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_106 (nat_lit 0) ec83087_4450_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_4450_1_703) (ec83087_4450_1_704 (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_4450_1_964) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_4450_1_703 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec83087_4450_1_106) ec83087_4450_1_537 ec83087_4450_1_234 ec83087_4450_1_247 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_4450_1_703 ec83087_4450_1_106 ec83087_4450_1_129 (nat_lit 10000000000) (ec83087_4450_1_701 (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_4450_1_964)) (ec83087_4450_1_704 ec83087_4450_1_18 ec83087_4450_1_537 ec83087_4450_1_259 ec83087_4450_1_697) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_4450_1_537 ec83087_4450_1_106 Bool.false (nat_lit 10000000000) (nat_lit 0) ec83087_4450_1_498)))

omit fit hm hL in
private theorem ec83087_4450_1_1175 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_73 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_537 (ec83087_4450_1_73 p) ec83087_4450_1_1172 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

omit fit hm hL in
private theorem ec83087_4450_1_1190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_747 (ec83087_4450_1_1187 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_747 (ec83087_4450_1_549 p) (ec83087_4450_1_1187 p L m ν) (ec83087_4450_1_1193 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_741 (ec83087_4450_1_1185 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_741 (ec83087_4450_1_616 p) (ec83087_4450_1_1185 p L m ν) (ec83087_4450_1_1213 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_735 (ec83087_4450_1_1182 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_735 (ec83087_4450_1_516 p L m ν) (ec83087_4450_1_1182 p L m ν) (ec83087_4450_1_1227 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_733 (ec83087_4450_1_1181 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_733 (ec83087_4450_1_669 p) (ec83087_4450_1_1181 p L m ν) (ec83087_4450_1_1267 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_629 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_723) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_723 (ec83087_4450_1_629 p) (ec83087_4450_1_1178 p L m ν) (ec83087_4450_1_1303 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_723 (ec83087_4450_1_1178 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_723 (ec83087_4450_1_629 p) (ec83087_4450_1_1178 p L m ν) (ec83087_4450_1_1303 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_455 p) ec83087_4450_1_51) ec83087_4450_1_980 → @Eq Real (ec83087_4450_1_629 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_455 p) ec83087_4450_1_51) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_937 ec83087_4450_1_980) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1194 p L m ν (ec83087_4450_1_629 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_455 p) ec83087_4450_1_51) ec83087_4450_1_937 ec83087_4450_1_980 (ec83087_4450_1_1340 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_715 (ec83087_4450_1_1173 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_715 (ec83087_4450_1_861 p) (ec83087_4450_1_1173 p L m ν) (ec83087_4450_1_1341 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_706 (ec83087_4450_1_1170 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_706 (ec83087_4450_1_149 p) (ec83087_4450_1_1170 p L m ν) (ec83087_4450_1_1362 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_699 (ec83087_4450_1_1169 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_699 (ec83087_4450_1_539 p L m ν) (ec83087_4450_1_1169 p L m ν) (ec83087_4450_1_1386 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_687 (ec83087_4450_1_1168 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_687 (ec83087_4450_1_425 p) (ec83087_4450_1_1168 p L m ν) (ec83087_4450_1_1399 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_661 (ec83087_4450_1_1165 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_661 (ec83087_4450_1_44 p) (ec83087_4450_1_1165 p L m ν) (ec83087_4450_1_1414 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_648 (ec83087_4450_1_1161 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_648 (ec83087_4450_1_43 p) (ec83087_4450_1_1161 p L m ν) (ec83087_4450_1_1427 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_634 (ec83087_4450_1_1160 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_634 (ec83087_4450_1_422 p) (ec83087_4450_1_1160 p L m ν) (ec83087_4450_1_1435 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_624 (ec83087_4450_1_1157 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_624 (ec83087_4450_1_430 p) (ec83087_4450_1_1157 p L m ν) (ec83087_4450_1_1445 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_611 (ec83087_4450_1_1155 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_611 (ec83087_4450_1_459 p) (ec83087_4450_1_1155 p L m ν) (ec83087_4450_1_1456 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_604 (ec83087_4450_1_1153 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_604 (ec83087_4450_1_434 p) (ec83087_4450_1_1153 p L m ν) (ec83087_4450_1_1465 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_587 (ec83087_4450_1_1137 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_587 (ec83087_4450_1_467 p) (ec83087_4450_1_1137 p L m ν) (ec83087_4450_1_1474 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_574 (ec83087_4450_1_1129 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_574 (ec83087_4450_1_507 p L m ν) (ec83087_4450_1_1129 p L m ν) (ec83087_4450_1_1479 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_561 (ec83087_4450_1_1126 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_561 (ec83087_4450_1_393 p) (ec83087_4450_1_1126 p L m ν) (ec83087_4450_1_1485 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_541 (ec83087_4450_1_1123 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_541 (ec83087_4450_1_92 ν) (ec83087_4450_1_1123 p L m ν) (ec83087_4450_1_1493 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_532 (ec83087_4450_1_1118 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_532 (ec83087_4450_1_108 m) (ec83087_4450_1_1118 p L m ν) (ec83087_4450_1_1497 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_523 (ec83087_4450_1_1114 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_523 (ec83087_4450_1_383 m ν) (ec83087_4450_1_1114 p L m ν) (ec83087_4450_1_1507 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_508 (ec83087_4450_1_1107 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_508 (ec83087_4450_1_418 p) (ec83087_4450_1_1107 p L m ν) (ec83087_4450_1_1515 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_496 (ec83087_4450_1_1103 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_496 (ec83087_4450_1_351 p L) (ec83087_4450_1_1103 p L m ν) (ec83087_4450_1_1522 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_480 (ec83087_4450_1_1098 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_480 ec83087_4450_1_50 (ec83087_4450_1_1098 p L m ν) (ec83087_4450_1_1527 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_458 (ec83087_4450_1_1086 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_458 ec83087_4450_1_47 (ec83087_4450_1_1086 p L m ν) (ec83087_4450_1_1535 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_444 (ec83087_4450_1_1079 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_444 (ec83087_4450_1_521 p L m ν) (ec83087_4450_1_1079 p) (ec83087_4450_1_1542 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_421 (ec83087_4450_1_1062 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_421 (ec83087_4450_1_452 p) (ec83087_4450_1_1062 p) (ec83087_4450_1_1551 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) ec83087_4450_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_397) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_397 ec83087_4450_1_51 (ec83087_4450_1_1054 p) (ec83087_4450_1_1555 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_397 (ec83087_4450_1_1054 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_397 ec83087_4450_1_51 (ec83087_4450_1_1054 p) (ec83087_4450_1_1555 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_455 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_387) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_387 (ec83087_4450_1_455 p) (ec83087_4450_1_1023 p) (ec83087_4450_1_1563 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_51 ec83087_4450_1_814 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_455 p) ec83087_4450_1_51) (Nat.add ec83087_4450_1_812 ec83087_4450_1_814) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1200 p L m ν (ec83087_4450_1_455 p) ec83087_4450_1_51 ec83087_4450_1_812 ec83087_4450_1_814 (ec83087_4450_1_1567 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_455 p) ec83087_4450_1_51) (Nat.add ec83087_4450_1_812 ec83087_4450_1_814) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1572 p L m ν (ec83087_4450_1_1562 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_629 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_455 p) ec83087_4450_1_51) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_937 ec83087_4450_1_980) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1354 p L m ν (ec83087_4450_1_1689 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_937 ec83087_4450_1_980) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1715 p L m ν ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec83087_4450_1_620 p) (ec83087_4450_1_432 p) Bool.false (nat_lit 12) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_4450_1_405 (ec83087_4450_1_432 p) Bool.false (nat_lit 12) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 12))) ((by decide +kernel))).1 ((ec83087_4450_1_373 p).1 (ec83087_4450_1_1175 p)))

variable (hP : P.Strong p.σ.a p.q)
include hP

omit fit hP hm hL in
private theorem ec83087_5791_1_12 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_39 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

omit fit hP hm hL in
private theorem ec83087_5791_1_140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_39 p).2

omit fit hP hm hL in
private theorem ec83087_5791_1_141 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_39 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)

omit fit hP hm hL in
private theorem ec83087_5791_1_145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_140 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
private theorem ec83087_5791_1_158 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_140 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LE.le Real Real.instLE (ec83087_5791_1_205 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_5791_1_205 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_965 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_222)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_222)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_222 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_222) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_151 p ec83087_5791_1_222 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_967 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_250)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_250)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_250 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_250) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_151 p ec83087_5791_1_250 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_968 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_166)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_166)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_166 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_166) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_143 p ec83087_5791_1_166 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_164)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_164)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_164) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_151 p ec83087_5791_1_164 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_5791_1_248 p) ec83087_5791_1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1108 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_250)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_250 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_967 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_197)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_197)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LE.le Real Real.instLE (ec83087_5791_1_205 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_197) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_422 p ec83087_5791_1_197 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_5791_1_1255 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1255 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1255 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_5791_1_1255 p))) (And (@LT.lt Real Real.instLT (ec83087_5791_1_1255 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec83087_5791_1_1255 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1255 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_5791_1_1255 p))) (@LE.le Real Real.instLE (ec83087_5791_1_1255 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec83087_5791_1_1255 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_5791_1_1255 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5791_1_1316 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5791_1_1316 p))) (ec83087_5791_1_1316 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_5791_1_1316 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5791_1_1315 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5791_1_1315 p))) (ec83087_5791_1_1315 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_5791_1_1315 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5791_1_1316 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1330 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5791_1_1315 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1360 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LT.lt Real Real.instLT (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1269 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1269 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1269 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1269 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1430 p).2.2.2.2

omit fit hP hm hL in
private theorem ec83087_5791_1_1521 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec83087_5791_1_1271 ec83087_5791_1_169) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec83087_5791_1_169) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec83087_5791_1_169) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec83087_5791_1_1271 ec83087_5791_1_169 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

omit fit hP hm hL in
private theorem ec83087_5791_1_1703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1316 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_5791_1_1316 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_5791_1_205 p) ec83087_5791_1_208 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1315 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1315 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_5791_1_1315 p)).2.1 (ec83087_5791_1_1107 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1769 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1614 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1614 p) (ec83087_5791_1_171 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1614 p) → @LT.lt Real Real.instLT (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1614 p) (ec83087_5791_1_171 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_5791_1_1614 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1614 p) (ec83087_5791_1_171 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_5791_1_1614 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1614 p) (ec83087_5791_1_171 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1614 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1614 p) (ec83087_5791_1_171 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1614 p) → @LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1614 p) (ec83087_5791_1_171 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_1614 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1614 p) (ec83087_5791_1_171 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_1614 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1614 p) (ec83087_5791_1_171 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1614 p) → @LE.le Real Real.instLE (ec83087_5791_1_1614 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1614 p) (ec83087_5791_1_171 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1614 p) (ec83087_5791_1_171 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1614 p) (ec83087_5791_1_171 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1614 p) (ec83087_5791_1_171 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1614 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1614 p) (ec83087_5791_1_171 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1614 p) (ec83087_5791_1_171 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1614 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_5791_1_1614 p) (ec83087_5791_1_171 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1907 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec83087_5791_1_1244 (ec83087_5791_1_1314 p)) (ec83087_5791_1_1314 p) Bool.false (nat_lit 12) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_5791_1_1244 (ec83087_5791_1_1314 p) Bool.false (nat_lit 12) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 12))

omit fit hP hm hL in
private theorem ec83087_5791_1_2047 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1341 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_5791_1_1378 p) (ec83087_5791_1_141 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2049 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1341 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_5791_1_1341 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_5791_1_141 p) (ec83087_5791_1_1378 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1355 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_248 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_5791_1_1355 p) (ec83087_5791_1_248 p) (ec83087_5791_1_12 p) (ec83087_5791_1_1376 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2190 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_227 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013

omit fit hP hm hL in
private theorem ec83087_5791_1_2198 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 ec83087_5791_1_227 ec83087_5791_1_2013 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013

omit fit hP hm hL in
private theorem ec83087_5791_1_2206 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_227 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013

omit fit hP hm hL in
private theorem ec83087_5791_1_2882 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec83087_5791_1_1627 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec83087_5791_1_1318 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_5791_1_1627 p) (ec83087_5791_1_1318 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_5791_1_280 (ec83087_5791_1_1318 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

omit fit hP hm hL in
private theorem ec83087_5791_1_3415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_166) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_968 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1242 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec83087_5791_1_969 p).1 (ec83087_5791_1_2047 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec83087_5791_1_1242 p) (ec83087_5791_1_145 p)))

omit fit hP hm hL in
private theorem ec83087_5791_1_3760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_171 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1256 p) (ec83087_5791_1_171 p) (ec83087_5791_1_3415 p) (ec83087_5791_1_158 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3810 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 ec83087_5791_1_14 ec83087_5791_1_903 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 ec83087_5791_1_14 ec83087_5791_1_1654 ec83087_5791_1_903 ec83087_5791_1_2198

omit fit hP hm hL in
private theorem ec83087_5791_1_4193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1430 p).1 (ec83087_5791_1_3760 p) ((ec83087_5791_1_965 p).1 (ec83087_5791_1_2047 p))

omit fit hP hm hL in
private theorem ec83087_5791_1_4306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1269 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1480 p).2.2.2.2.2.2.1 (ec83087_5791_1_4193 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1627 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1318 p) (ec83087_5791_1_1627 p) ((ec83087_5791_1_1312 p).2.1 ((ec83087_5791_1_967 p).1 (ec83087_5791_1_2047 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_5791_1_1627 p) (ec83087_5791_1_1318 p) (ec83087_5791_1_2882 p))

omit fit hP hm hL in
private theorem ec83087_5791_1_4684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1614 p) (ec83087_5791_1_171 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1614 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1769 p).2.2.2.2.2.2.2.2.2.2.1 ((ec83087_5791_1_1769 p).1 (ec83087_5791_1_4334 p) (ec83087_5791_1_3760 p))

omit fit hP hm hL in
private theorem ec83087_5791_1_5130 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1654 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 (Nat.add ec83087_5791_1_943 ec83087_5791_1_1257) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1654 (nat_lit 0) (ec83087_5791_1_306 ec83087_5791_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_5791_1_2211) (ec83087_5791_1_2206 ec83087_5791_1_14 ec83087_5791_1_1654 ec83087_5791_1_903 ec83087_5791_1_2198) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_2211 ec83087_5791_1_943 ec83087_5791_1_1257 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_2211 ec83087_5791_1_620 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_2211 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 (nat_lit 0) ec83087_5791_1_357 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_5791_1_2211) (ec83087_5791_1_2190 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_5791_1_3810) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_2211 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec83087_5791_1_280) ec83087_5791_1_1654 ec83087_5791_1_629 ec83087_5791_1_697 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_2211 ec83087_5791_1_280 ec83087_5791_1_340 (nat_lit 10000000000) (ec83087_5791_1_2206 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_5791_1_3810)) (ec83087_5791_1_2190 ec83087_5791_1_14 ec83087_5791_1_1654 ec83087_5791_1_903 ec83087_5791_1_2198) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_5791_1_1654 ec83087_5791_1_280 Bool.false (nat_lit 10000000000) (nat_lit 0) ec83087_5791_1_1521)))

omit fit hP hm hL in
private theorem ec83087_5791_1_5139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_205 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1654 (ec83087_5791_1_205 p) ec83087_5791_1_5130 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_5141 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_197) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1184 p).1 (ec83087_5791_1_5139 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5156 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1921 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1314 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 12) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec83087_5791_1_1921 p) (ec83087_5791_1_1314 p) Bool.false (nat_lit 12) (nat_lit 1) (ec83087_5791_1_1907 p) ((by decide +kernel))).1 (ec83087_5791_1_5141 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5202 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) d t_1 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5207 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_5204 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_5791_1_5204 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_5204 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_5204 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_5204 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_5204 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5214 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_5791_1_5204 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5215 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5791_1_5204 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5216 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_5204 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_5204 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5225 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_280 ec83087_5791_1_2374 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280) (Nat.mul n ec83087_5791_1_2374) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5210 p m ν t ec83087_5791_1_280 ec83087_5791_1_2374

omit fit hP hm hL in
private theorem ec83087_5791_1_5370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_2267 (ec83087_5791_1_5175 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_2267 (ec83087_5791_1_1308 p) (ec83087_5791_1_5175 p m ν t) (ec83087_5791_1_5202 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (ec83087_5791_1_1601 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_2235) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_2235 (ec83087_5791_1_1601 p) (ec83087_5791_1_5166 p m ν t) (ec83087_5791_1_5370 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_2235 (ec83087_5791_1_5166 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_2235 (ec83087_5791_1_1601 p) (ec83087_5791_1_5166 p m ν t) (ec83087_5791_1_5370 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_2204 (ec83087_5791_1_5152 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_2204 (ec83087_5791_1_1672 p) (ec83087_5791_1_5152 p m ν t) (ec83087_5791_1_5409 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (ec83087_5791_1_1672 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_2204) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_2204 (ec83087_5791_1_1672 p) (ec83087_5791_1_5152 p m ν t) (ec83087_5791_1_5409 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_362 p) ec83087_5791_1_3165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1672 p) (ec83087_5791_1_362 p)) (Nat.add ec83087_5791_1_3336 ec83087_5791_1_3165) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5215 p m ν t (ec83087_5791_1_1672 p) (ec83087_5791_1_362 p) ec83087_5791_1_3336 ec83087_5791_1_3165 (ec83087_5791_1_5531 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_2118 (ec83087_5791_1_5135 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_2118 (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_5135 p m ν t) (ec83087_5791_1_5530 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1928 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_2067) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_2067 (ec83087_5791_1_1928 p) (ec83087_5791_1_5122 p m ν t) (ec83087_5791_1_5625 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_2067 (ec83087_5791_1_5122 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_2067 (ec83087_5791_1_1928 p) (ec83087_5791_1_5122 p m ν t) (ec83087_5791_1_5625 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5830 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_1877 p) ec83087_5791_1_4114 → @Eq Real (ec83087_5791_1_1928 p) (ec83087_5791_1_1877 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3282 ec83087_5791_1_4114) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5209 p m ν t (ec83087_5791_1_1928 p) (ec83087_5791_1_1877 p) ec83087_5791_1_3282 ec83087_5791_1_4114 (ec83087_5791_1_5746 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5872 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_2030 (ec83087_5791_1_5080 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_2030 (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_5080 p m ν t) (ec83087_5791_1_5748 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5966 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1977 (ec83087_5791_1_5042 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1977 (ec83087_5791_1_2103 p) (ec83087_5791_1_5042 p m ν t) (ec83087_5791_1_5872 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6076 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1960 (ec83087_5791_1_4974 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1960 (ec83087_5791_1_1972 p) (ec83087_5791_1_4974 p m ν t) (ec83087_5791_1_5966 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6078 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1972 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_1960) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_1960 (ec83087_5791_1_1972 p) (ec83087_5791_1_4974 p m ν t) (ec83087_5791_1_5966 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6162 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_1498 p) ec83087_5791_1_3798 → @Eq Real (ec83087_5791_1_1972 p) (ec83087_5791_1_1498 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3206 ec83087_5791_1_3798) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5209 p m ν t (ec83087_5791_1_1972 p) (ec83087_5791_1_1498 p) ec83087_5791_1_3206 ec83087_5791_1_3798 (ec83087_5791_1_6078 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1891 (ec83087_5791_1_4907 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1891 (ec83087_5791_1_3169 p) (ec83087_5791_1_4907 p m ν t) (ec83087_5791_1_6076 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (ec83087_5791_1_362 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_1880) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_1880 (ec83087_5791_1_362 p) (ec83087_5791_1_4896 p m ν t) (ec83087_5791_1_6195 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1880 (ec83087_5791_1_4896 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1880 (ec83087_5791_1_362 p) (ec83087_5791_1_4896 p m ν t) (ec83087_5791_1_6195 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_362 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_1880) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_1880 (ec83087_5791_1_362 p) (ec83087_5791_1_4896 p m ν t) (ec83087_5791_1_6195 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1308 p)) ec83087_5791_1_3424 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_362 p) (ec83087_5791_1_1308 p))) (Nat.add ec83087_5791_1_3152 ec83087_5791_1_3424) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5214 p m ν t (ec83087_5791_1_362 p) (ec83087_5791_1_1308 p) ec83087_5791_1_3152 ec83087_5791_1_3424 (ec83087_5791_1_6313 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1820 (ec83087_5791_1_4884 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1820 (ec83087_5791_1_262 m) (ec83087_5791_1_4884 p m ν t) (ec83087_5791_1_6312 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1765 (ec83087_5791_1_4870 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1765 (ec83087_5791_1_157 p) (ec83087_5791_1_4870 p m ν t) (ec83087_5791_1_6434 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (ec83087_5791_1_157 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_1765) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_1765 (ec83087_5791_1_157 p) (ec83087_5791_1_4870 p m ν t) (ec83087_5791_1_6434 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_5791_1_157 p)) (Nat.mul (nat_lit 80) ec83087_5791_1_3090) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5210 p m ν t (ec83087_5791_1_157 p) ec83087_5791_1_3090 (nat_lit 80) (ec83087_5791_1_6520 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_362 p) (ec83087_5791_1_1308 p))) (Nat.add ec83087_5791_1_3152 ec83087_5791_1_3424) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6404 p m ν t (ec83087_5791_1_5206 p m ν t ec83087_5791_1_2267 (ec83087_5791_1_1308 p) (ec83087_5791_1_5175 p m ν t) (ec83087_5791_1_5202 p m ν t))

omit fit hP hm hL in
private theorem ec83087_5791_1_6580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (ec83087_5791_1_1315 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_1712) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_1712 (ec83087_5791_1_1315 p) (ec83087_5791_1_4845 p m ν t) (ec83087_5791_1_6518 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1712 (ec83087_5791_1_4845 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1712 (ec83087_5791_1_1315 p) (ec83087_5791_1_4845 p m ν t) (ec83087_5791_1_6518 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_1601 p) ec83087_5791_1_3364 → @Eq Real (ec83087_5791_1_1601 p) (ec83087_5791_1_1501 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4132 ec83087_5791_1_3364) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5212 p m ν t (ec83087_5791_1_1501 p) (ec83087_5791_1_1601 p) ec83087_5791_1_4132 ec83087_5791_1_3364 (ec83087_5791_1_6570 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_451 ec83087_5791_1_2389 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1315 p) ec83087_5791_1_451) (Nat.add ec83087_5791_1_3059 ec83087_5791_1_2389) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5215 p m ν t (ec83087_5791_1_1315 p) ec83087_5791_1_451 ec83087_5791_1_3059 ec83087_5791_1_2389 (ec83087_5791_1_6580 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1417 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_1659) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_1659 (ec83087_5791_1_1417 p) (ec83087_5791_1_4815 p m ν t) (ec83087_5791_1_6582 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1659 (ec83087_5791_1_4815 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1659 (ec83087_5791_1_1417 p) (ec83087_5791_1_4815 p m ν t) (ec83087_5791_1_6582 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_157 p) ec83087_5791_1_3090 → @LE.le Real Real.instLE (ec83087_5791_1_1417 p) (ec83087_5791_1_157 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3016 ec83087_5791_1_3090) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5216 p m ν t (ec83087_5791_1_1417 p) (ec83087_5791_1_157 p) ec83087_5791_1_3016 ec83087_5791_1_3090 (ec83087_5791_1_6630 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (ec83087_5791_1_1316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_1639) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_1639 (ec83087_5791_1_1316 p) (ec83087_5791_1_4767 p m ν t) (ec83087_5791_1_6632 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1639 (ec83087_5791_1_4767 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1639 (ec83087_5791_1_1316 p) (ec83087_5791_1_4767 p m ν t) (ec83087_5791_1_6632 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1672 p) (ec83087_5791_1_362 p)) (Nat.add ec83087_5791_1_3336 ec83087_5791_1_3165) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5589 p m ν t (ec83087_5791_1_6311 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6739 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_451 ec83087_5791_1_2389 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1316 p) ec83087_5791_1_451) (Nat.add ec83087_5791_1_2999 ec83087_5791_1_2389) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5215 p m ν t (ec83087_5791_1_1316 p) ec83087_5791_1_451 ec83087_5791_1_2999 ec83087_5791_1_2389 (ec83087_5791_1_6685 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1602 (ec83087_5791_1_4742 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1602 (ec83087_5791_1_289 ν) (ec83087_5791_1_4742 p m t) (ec83087_5791_1_6687 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6801 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1562 (ec83087_5791_1_4710 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1562 (ec83087_5791_1_1418 p) (ec83087_5791_1_4710 p m t) (ec83087_5791_1_6743 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6802 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1418 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_1562) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_1562 (ec83087_5791_1_1418 p) (ec83087_5791_1_4710 p m t) (ec83087_5791_1_6743 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1601 p) (ec83087_5791_1_1501 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4132 ec83087_5791_1_3364) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6608 p m ν t (ec83087_5791_1_5407 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4132 ec83087_5791_1_3364) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6821 p m ν t (ec83087_5791_1_4306 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6844 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_363 p) ec83087_5791_1_2589 → @LE.le Real Real.instLE (ec83087_5791_1_1418 p) (ec83087_5791_1_363 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2964 ec83087_5791_1_2589) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5216 p m ν t (ec83087_5791_1_1418 p) (ec83087_5791_1_363 p) ec83087_5791_1_2964 ec83087_5791_1_2589 (ec83087_5791_1_6802 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6856 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1301 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_1500) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_1500 (ec83087_5791_1_1301 p) (ec83087_5791_1_4644 p m t) (ec83087_5791_1_6801 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1500 (ec83087_5791_1_4644 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1500 (ec83087_5791_1_1301 p) (ec83087_5791_1_4644 p m t) (ec83087_5791_1_6801 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6886 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ (nat_lit 644245094399)) ec83087_5791_1_4455) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t ec83087_5791_1_4455 Bool.false (nat_lit 644245094399) (ec83087_5791_1_6826 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6910 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_267 p) ec83087_5791_1_3126 → @Eq Real (ec83087_5791_1_1301 p) (ec83087_5791_1_267 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2897 ec83087_5791_1_3126) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5209 p m ν t (ec83087_5791_1_1301 p) (ec83087_5791_1_267 p) ec83087_5791_1_2897 ec83087_5791_1_3126 (ec83087_5791_1_6856 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6913 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1446 (ec83087_5791_1_4627 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1446 ec83087_5791_1_142 (ec83087_5791_1_4627 p m t) (ec83087_5791_1_6858 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6952 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1407 (ec83087_5791_1_4603 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1407 ec83087_5791_1_146 (ec83087_5791_1_4603 p m t) (ec83087_5791_1_6913 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6990 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1343 (ec83087_5791_1_4500 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1343 (ec83087_5791_1_1963 m t) (ec83087_5791_1_4500 p m t) (ec83087_5791_1_6952 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7026 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1287 (ec83087_5791_1_4366 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1287 (ec83087_5791_1_1889 m t) (ec83087_5791_1_4366 p) (ec83087_5791_1_6990 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7076 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1252 (ec83087_5791_1_4252 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1252 (ec83087_5791_1_1383 p) (ec83087_5791_1_4252 p) (ec83087_5791_1_7026 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7114 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) ec83087_5791_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_1208) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_1208 ec83087_5791_1_150 (ec83087_5791_1_4166 p) (ec83087_5791_1_7076 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7116 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1208 (ec83087_5791_1_4166 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1208 ec83087_5791_1_150 (ec83087_5791_1_4166 p) (ec83087_5791_1_7076 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7161 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (ec83087_5791_1_1382 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_1139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_1139 (ec83087_5791_1_1382 p) (ec83087_5791_1_3987 p) (ec83087_5791_1_7116 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7163 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1139 (ec83087_5791_1_3987 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1139 (ec83087_5791_1_1382 p) (ec83087_5791_1_3987 p) (ec83087_5791_1_7116 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7171 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1928 p) (ec83087_5791_1_1877 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3282 ec83087_5791_1_4114) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5830 p m ν t (ec83087_5791_1_6731 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3282 ec83087_5791_1_4114) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7171 p m ν t (ec83087_5791_1_4684 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_150 ec83087_5791_1_2723 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1382 p) ec83087_5791_1_150) (Nat.add ec83087_5791_1_2692 ec83087_5791_1_2723) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5215 p m ν t (ec83087_5791_1_1382 p) ec83087_5791_1_150 ec83087_5791_1_2692 ec83087_5791_1_2723 (ec83087_5791_1_7161 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1063 (ec83087_5791_1_3521 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1063 (ec83087_5791_1_2035 p) (ec83087_5791_1_3521 p) (ec83087_5791_1_7163 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ (nat_lit 644245094399)) ec83087_5791_1_4434) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t ec83087_5791_1_4434 Bool.false (nat_lit 644245094399) (ec83087_5791_1_7189 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (ec83087_5791_1_363 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_930) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_930 (ec83087_5791_1_363 p) (ec83087_5791_1_3256 p) (ec83087_5791_1_7210 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_930 (ec83087_5791_1_3256 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_930 (ec83087_5791_1_363 p) (ec83087_5791_1_3256 p) (ec83087_5791_1_7210 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_4464 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4444 ec83087_5791_1_4464) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5213 p m ν t ec83087_5791_1_4444 ec83087_5791_1_4464 Bool.false Bool.false (ec83087_5791_1_7221 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1381 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_616) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_616 (ec83087_5791_1_1381 p) (ec83087_5791_1_2750 p) (ec83087_5791_1_7237 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_616 (ec83087_5791_1_2750 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_616 (ec83087_5791_1_1381 p) (ec83087_5791_1_2750 p) (ec83087_5791_1_7237 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_428 (ec83087_5791_1_2381 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_428 (ec83087_5791_1_410 p) (ec83087_5791_1_2381 p) (ec83087_5791_1_7262 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5791_1_1381 p))) (Nat.mul (nat_lit 65536) ec83087_5791_1_2548) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5211 p m ν t (ec83087_5791_1_1381 p) ec83087_5791_1_2548 (nat_lit 65536) (ec83087_5791_1_7260 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_200 (ec83087_5791_1_1745 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_200 ec83087_5791_1_1289 (ec83087_5791_1_1745 p) (ec83087_5791_1_7293 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_1549 p) ec83087_5791_1_3860 → @LT.lt Real Real.instLT (ec83087_5791_1_1439 p) (ec83087_5791_1_1549 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2578 ec83087_5791_1_3860) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5217 p m ν t (ec83087_5791_1_1439 p) (ec83087_5791_1_1549 p) ec83087_5791_1_2578 ec83087_5791_1_3860 (ec83087_5791_1_7294 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1379 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_121) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_121 (ec83087_5791_1_1379 p) ec83087_5791_1_749 (ec83087_5791_1_7333 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_121 ec83087_5791_1_749 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_121 (ec83087_5791_1_1379 p) ec83087_5791_1_749 (ec83087_5791_1_7333 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2180688621548613905737599514169592395304960)) (ec83087_5791_1_7367 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5791_1_1379 p))) (Nat.mul (nat_lit 65536) ec83087_5791_1_2404) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5211 p m ν t (ec83087_5791_1_1379 p) ec83087_5791_1_2404 (nat_lit 65536) (ec83087_5791_1_7366 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_5791_1_280) (Nat.mul (nat_lit 1048576) ec83087_5791_1_2374) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5225 p m ν t (nat_lit 1048576) (ec83087_5791_1_7405 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_1535 p) ec83087_5791_1_3833 → @LT.lt Real Real.instLT (ec83087_5791_1_1434 p) (ec83087_5791_1_1535 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2443 ec83087_5791_1_3833) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5217 p m ν t (ec83087_5791_1_1434 p) (ec83087_5791_1_1535 p) ec83087_5791_1_2443 ec83087_5791_1_3833 (ec83087_5791_1_7407 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LE.le Real Real.instLE (ec83087_5791_1_1417 p) (ec83087_5791_1_157 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3016 ec83087_5791_1_3090) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6663 p m ν t (ec83087_5791_1_6520 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3016 ec83087_5791_1_3090) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7458 p m ν t (ec83087_5791_1_2049 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ (nat_lit 45095583743999)) ec83087_5791_1_4013) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t ec83087_5791_1_4013 Bool.false (nat_lit 45095583743999) (ec83087_5791_1_7459 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_4157 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4028 ec83087_5791_1_4157) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5213 p m ν t ec83087_5791_1_4028 ec83087_5791_1_4157 Bool.false Bool.true (ec83087_5791_1_7504 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1301 p) (ec83087_5791_1_267 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2897 ec83087_5791_1_3126) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6910 p m ν t (ec83087_5791_1_6562 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2897 ec83087_5791_1_3126) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7646 p m ν t (ec83087_5791_1_1108 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ (nat_lit 644264755199)) ec83087_5791_1_3977) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t ec83087_5791_1_3977 Bool.false (nat_lit 644264755199) (ec83087_5791_1_7647 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_3873 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3999 ec83087_5791_1_3873) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5213 p m ν t ec83087_5791_1_3999 ec83087_5791_1_3873 Bool.false Bool.false (ec83087_5791_1_7671 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8003 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LE.le Real Real.instLE (ec83087_5791_1_1418 p) (ec83087_5791_1_363 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2964 ec83087_5791_1_2589) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6844 p m ν t (ec83087_5791_1_7236 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8005 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2964 ec83087_5791_1_2589) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8003 p m ν t (ec83087_5791_1_2104 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_8018 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1315 p) ec83087_5791_1_451) (Nat.add ec83087_5791_1_3059 ec83087_5791_1_2389) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6618 p m ν t (ec83087_5791_1_7446 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8024 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ (nat_lit 29553841762467839999999)) ec83087_5791_1_3859) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t ec83087_5791_1_3859 Bool.false (nat_lit 29553841762467839999999) (ec83087_5791_1_8005 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8034 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4444 ec83087_5791_1_4464) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7258 p m ν t (ec83087_5791_1_6886 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8052 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1316 p) ec83087_5791_1_451) (Nat.add ec83087_5791_1_2999 ec83087_5791_1_2389) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6739 p m ν t (ec83087_5791_1_7446 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8065 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1382 p) ec83087_5791_1_150) (Nat.add ec83087_5791_1_2692 ec83087_5791_1_2723) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7209 p m ν t (ec83087_5791_1_7114 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1972 p) (ec83087_5791_1_1498 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3206 ec83087_5791_1_3798) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6162 p m ν t (ec83087_5791_1_8065 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3206 ec83087_5791_1_3798) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8184 p m ν t (ec83087_5791_1_5156 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_8194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ (nat_lit 644254924799)) ec83087_5791_1_4296) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t ec83087_5791_1_4296 Bool.false (nat_lit 644254924799) (ec83087_5791_1_8187 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LT.lt Real Real.instLT (ec83087_5791_1_1439 p) (ec83087_5791_1_1549 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2578 ec83087_5791_1_3860) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7339 p m ν t (ec83087_5791_1_8018 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2578 ec83087_5791_1_3860) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8327 p m ν t (ec83087_5791_1_1705 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_8336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ (nat_lit 45095583743999)) ec83087_5791_1_4197) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t ec83087_5791_1_4197 Bool.true (nat_lit 45095583743999) (ec83087_5791_1_8328 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_4305 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4209 ec83087_5791_1_4305) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5213 p m ν t ec83087_5791_1_4209 ec83087_5791_1_4305 Bool.true Bool.false (ec83087_5791_1_8336 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LT.lt Real Real.instLT (ec83087_5791_1_1434 p) (ec83087_5791_1_1535 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2443 ec83087_5791_1_3833) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7449 p m ν t (ec83087_5791_1_8052 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2443 ec83087_5791_1_3833) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8351 p m ν t (ec83087_5791_1_1703 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_8359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ (nat_lit 65536)) ec83087_5791_1_4141) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t ec83087_5791_1_4141 Bool.true (nat_lit 65536) (ec83087_5791_1_8352 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3999 ec83087_5791_1_3873) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7700 p m ν t (ec83087_5791_1_8024 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_4604 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4502 ec83087_5791_1_4604) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5213 p m ν t ec83087_5791_1_4502 ec83087_5791_1_4604 Bool.false Bool.true (ec83087_5791_1_8390 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4028 ec83087_5791_1_4157) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7550 p m ν t (ec83087_5791_1_8359 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4209 ec83087_5791_1_4305) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8340 p m ν t (ec83087_5791_1_8194 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_4816 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4675 ec83087_5791_1_4816) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5213 p m ν t ec83087_5791_1_4675 ec83087_5791_1_4816 Bool.true Bool.false (ec83087_5791_1_8568 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4675 ec83087_5791_1_4816) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8570 p m ν t (ec83087_5791_1_8034 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4502 ec83087_5791_1_4604) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8395 p m ν t (ec83087_5791_1_8516 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_5044 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4867 ec83087_5791_1_5044) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5213 p m ν t ec83087_5791_1_4867 ec83087_5791_1_5044 Bool.true Bool.true (ec83087_5791_1_8604 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4867 ec83087_5791_1_5044) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8607 p m ν t (ec83087_5791_1_8601 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8660_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_5233 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_5219 ec83087_5791_1_5233) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5213 p m ν t ec83087_5791_1_5219 ec83087_5791_1_5233 Bool.true Bool.true (ec83087_5791_1_8659 p m ν t)

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8660_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8660_q842_oai
