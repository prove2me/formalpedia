-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_6659_1_545_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:30:31.735361+00:00
-- url     : https://prove2.me/submissions/fd701cc1-08e3-40c7-a3fd-12d033e9818e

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
import Definitions.hex_bc.hex_35.Def_OAIQ841OZ024
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_42.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_s841
import Theorems.hex_b4.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s841
import Theorems.hex_64.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s841
import Theorems.hex_8f.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s841
import Theorems.hex_0a.hex_32.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s841
import Theorems.hex_49.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_s841
import Theorems.hex_36.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_s841
import Theorems.hex_55.hex_bb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_s841
import Theorems.hex_d9.hex_4d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s841
import Theorems.hex_4a.hex_00.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_s841
import Theorems.hex_ca.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s841
import Theorems.hex_66.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s841
import Theorems.hex_50.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_s841
import Theorems.hex_12.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_s841
import Theorems.hex_d2.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_s841
import Theorems.hex_fb.hex_53.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_s841
import Theorems.hex_c1.hex_c2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_s841
import Theorems.hex_f0.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_c9.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_s841
import Theorems.hex_7f.hex_08.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_49.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
import Theorems.hex_ec.hex_ef.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

private theorem den_ge (b : Bool) : 69 / 100 < den b := by
  cases b
  · norm_num [den]
  · simpa [den] using lt_trans (by norm_num) Real.log_two_gt_d9

private theorem den_pos (b : Bool) : 0 < den b := lt_trans (by norm_num) (den_ge b)

theorem L_neg (b : Bool) (x : ℝ) : L b (-x) = L b x := by rw [L_eq, L_eq, Real.log_neg_eq_log]

private theorem L_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    L b (x * y) = L b x + L b y := by simp [L_eq, Real.log_mul hx hy, add_div]

private theorem L_le (hx : 0 < x) (h : x ≤ y) : L b x ≤ L b y := by
  rw [L_eq, L_eq]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx h) (den_pos b).le

private theorem swell_pos (n : Nat) (x : ℝ) : 0 < swell n x ↔ 0 < x := by
  unfold swell; cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true]; try rfl
  · exact mul_pos_iff_of_pos_left (by positivity)

private theorem L_swell (b neg : Bool) (n : Nat) (x : ℝ) (hx : 0 < sgn neg x) :
    L b (swell n (sgn neg x)) = amount b n x := by
  have e : L b (sgn neg x) = L b x := by cases neg <;> simp [sgn, L_neg]
  unfold amount swell
  cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true] <;> try rfl
  · rw [L_mul (by positivity) hx.ne', e]
    push_cast
    simp [L_eq, Real.log_pow, mul_div_assoc, add_comm]

  · exact e
theorem compareLe (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) ≤ swell n (sgn sy y)) :
    amount b m x ≤ amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans_le h))]
  exact L_le h0 h

end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height, transfer, and paying for all collapse steps

Charge the unit specializations by a single normalized weight: 1 at
archimedean places, plus the height charges of moves and samples
divided by their respective bounds. Places of very high weight
can be thrown out. This is useful because in estimating a trail's
total precision we charge only for the instruction sizes in the
*first* machine.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith Emb

variable {e : Layout} {w : e.WorldData} {z : e.SampleData} {G : Strategy e.setup}
  {t r : ℝ}

variable [Big e]

private theorem ec23643_6659_1_6 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.large_s841 e ec_h0

private theorem ec23643_6659_1_16 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec23643_6659_1_40 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_23 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_6659_1_23 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_23 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_6659_1_23 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_6659_1_23 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_6659_1_23 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_23 e) → @LE.le Real Real.instLE (ec23643_6659_1_23 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_6659_1_23 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec23643_6659_1_23 e)

private theorem ec23643_6659_1_55 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec23643_6659_1_36 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec23643_6659_1_36 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec23643_6659_1_36

private theorem ec23643_6659_1_100 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_23 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_6659_1_23 e) ec23643_6659_1_22)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_6659_1_23 e) ec23643_6659_1_22)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_6659_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_6659_1_23 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_23 e) → @LE.le Real Real.instLE (ec23643_6659_1_23 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_6659_1_23 e) ec23643_6659_1_22) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_6659_1_40 e ec23643_6659_1_22 ((by decide +kernel))).2

private theorem ec23643_6659_1_101 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_23 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_6659_1_23 e) ec23643_6659_1_17)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_6659_1_23 e) ec23643_6659_1_17)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_6659_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_6659_1_23 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_23 e) → @LE.le Real Real.instLE (ec23643_6659_1_23 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_6659_1_23 e) ec23643_6659_1_17) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_6659_1_40 e ec23643_6659_1_17 ((by decide +kernel))).2

private theorem ec23643_6659_1_112 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_6659_1_23 e) ec23643_6659_1_22)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_6659_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_6659_1_23 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_6659_1_100 e).2.1

private theorem ec23643_6659_1_127 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec23643_6659_1_125)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec23643_6659_1_125)) ec23643_6659_1_125) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec23643_6659_1_125

private theorem ec23643_6659_1_129 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec23643_6659_1_125)) ec23643_6659_1_125 :=
  ec23643_6659_1_127.2

private theorem ec23643_6659_1_130 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec23643_6659_1_125) :=
  ec23643_6659_1_127.1

private theorem ec23643_6659_1_157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec23643_6659_1_151 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec23643_6659_1_151 e))) (ec23643_6659_1_151 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec23643_6659_1_151 e)

private theorem ec23643_6659_1_181 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec23643_6659_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec23643_6659_1_25)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec23643_6659_1_125 ec23643_6659_1_25 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100))

private theorem ec23643_6659_1_209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_74 e w) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_161 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_74 e w) (ec23643_6659_1_161 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_74 e w) → @LT.lt Real Real.instLT (ec23643_6659_1_161 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_74 e w) (ec23643_6659_1_161 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_6659_1_74 e w) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_161 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_74 e w) (ec23643_6659_1_161 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_6659_1_74 e w) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec23643_6659_1_161 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_74 e w) (ec23643_6659_1_161 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_74 e w) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_161 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_74 e w) (ec23643_6659_1_161 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_74 e w) → @LE.le Real Real.instLE (ec23643_6659_1_161 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_74 e w) (ec23643_6659_1_161 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_6659_1_74 e w) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_161 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_74 e w) (ec23643_6659_1_161 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_6659_1_74 e w) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec23643_6659_1_161 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_74 e w) (ec23643_6659_1_161 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_74 e w) → @LE.le Real Real.instLE (ec23643_6659_1_74 e w) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_74 e w) (ec23643_6659_1_161 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_161 e) → @LE.le Real Real.instLE (ec23643_6659_1_161 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_74 e w) (ec23643_6659_1_161 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_74 e w) (ec23643_6659_1_161 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_74 e w) (ec23643_6659_1_161 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_6659_1_74 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_6659_1_161 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_74 e w) (ec23643_6659_1_161 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_74 e w) (ec23643_6659_1_161 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_6659_1_74 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_6659_1_161 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec23643_6659_1_74 e w) (ec23643_6659_1_161 e)

private theorem ec23643_6659_1_225 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_6659_1_14 ec23643_6659_1_203 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec23643_6659_1_14 ec23643_6659_1_203) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_6659_1_14 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec23643_6659_1_14 ec23643_6659_1_203

private theorem ec23643_6659_1_226 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_6659_1_14 ec23643_6659_1_203 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec23643_6659_1_14 ec23643_6659_1_203) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_6659_1_14 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec23643_6659_1_14 ec23643_6659_1_203

private theorem ec23643_6659_1_227 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_6659_1_14 ec23643_6659_1_203 ec23643_6659_1_14 ec23643_6659_1_203 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec23643_6659_1_14 ec23643_6659_1_203

private theorem ec23643_6659_1_234 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_6659_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_6659_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec23643_6659_1_228

private theorem ec23643_6659_1_237 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_6659_1_228 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_6659_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec23643_6659_1_228

private theorem ec23643_6659_1_254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_6659_1_23 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_6659_1_128 (ec23643_6659_1_23 e) ec23643_6659_1_130 (ec23643_6659_1_6 e ec_h0)

private theorem ec23643_6659_1_255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_6659_1_128) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_6659_1_23 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec23643_6659_1_128 (ec23643_6659_1_23 e) (ec23643_6659_1_6 e ec_h0) ec23643_6659_1_130

private theorem ec23643_6659_1_276 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @LT.lt Real (@Preorder.toLT Real Real.instPreorder) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Transcendence.Mobile.World.H (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) w) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_74 e w) (ec23643_6659_1_161 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (hpos : @LT.lt Real (@Preorder.toLT Real Real.instPreorder) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Transcendence.Mobile.World.H (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) w)) ↦ (ec23643_6659_1_209 e w).1 hpos (ec23643_6659_1_157 e).1

private theorem ec23643_6659_1_277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_6659_1_34 (ec23643_6659_1_269 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec23643_6659_1_34 (ec23643_6659_1_269 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_6659_1_34 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 1216) ec23643_6659_1_34 (ec23643_6659_1_269 e)

private theorem ec23643_6659_1_278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_6659_1_34 (ec23643_6659_1_269 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_6659_1_34 (ec23643_6659_1_269 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 1216) ec23643_6659_1_34 (ec23643_6659_1_269 e)

private theorem ec23643_6659_1_279 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_6659_1_34 (ec23643_6659_1_269 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec23643_6659_1_34 (ec23643_6659_1_269 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_6659_1_34 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 1216) ec23643_6659_1_34 (ec23643_6659_1_269 e)

private theorem ec23643_6659_1_281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_6659_1_34 (ec23643_6659_1_269 e) ec23643_6659_1_34 (ec23643_6659_1_269 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 1216) ec23643_6659_1_34 (ec23643_6659_1_269 e)

private theorem ec23643_6659_1_282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_280 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_280 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_6659_1_280 e)

private theorem ec23643_6659_1_283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_145 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_221 e w) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_145 e) (ec23643_6659_1_221 e w))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_145 e) → @LT.lt Real Real.instLT (ec23643_6659_1_221 e w) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_145 e) (ec23643_6659_1_221 e w)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_6659_1_145 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_221 e w) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_145 e) (ec23643_6659_1_221 e w)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_6659_1_145 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec23643_6659_1_221 e w) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_145 e) (ec23643_6659_1_221 e w))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_145 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_221 e w) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_145 e) (ec23643_6659_1_221 e w))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_145 e) → @LE.le Real Real.instLE (ec23643_6659_1_221 e w) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_145 e) (ec23643_6659_1_221 e w)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_6659_1_145 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_221 e w) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_145 e) (ec23643_6659_1_221 e w)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_6659_1_145 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec23643_6659_1_221 e w) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_145 e) (ec23643_6659_1_221 e w))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_145 e) → @LE.le Real Real.instLE (ec23643_6659_1_145 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_145 e) (ec23643_6659_1_221 e w)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_6659_1_221 e w) → @LE.le Real Real.instLE (ec23643_6659_1_221 e w) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_145 e) (ec23643_6659_1_221 e w)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_145 e) (ec23643_6659_1_221 e w)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_145 e) (ec23643_6659_1_221 e w))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_6659_1_145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_6659_1_221 e w)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_145 e) (ec23643_6659_1_221 e w)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_6659_1_145 e) (ec23643_6659_1_221 e w))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_6659_1_145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_6659_1_221 e w)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec23643_6659_1_145 e) (ec23643_6659_1_221 e w)

private theorem ec23643_6659_1_312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_6659_1_48 (ec23643_6659_1_302 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_6659_1_48 (ec23643_6659_1_302 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 14640) ec23643_6659_1_48 (ec23643_6659_1_302 e)

private theorem ec23643_6659_1_315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_6659_1_48 (ec23643_6659_1_302 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec23643_6659_1_48 (ec23643_6659_1_302 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_6659_1_48 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 14640) ec23643_6659_1_48 (ec23643_6659_1_302 e)

private theorem ec23643_6659_1_316 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_6659_1_48 (ec23643_6659_1_302 e) ec23643_6659_1_48 (ec23643_6659_1_302 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 14640) ec23643_6659_1_48 (ec23643_6659_1_302 e)

private theorem ec23643_6659_1_317 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_6659_1_48 (ec23643_6659_1_302 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec23643_6659_1_48 (ec23643_6659_1_302 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_6659_1_48 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 14640) ec23643_6659_1_48 (ec23643_6659_1_302 e)

private theorem ec23643_6659_1_318 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_314 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_314 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_6659_1_314 e)

private theorem ec23643_6659_1_319 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_314 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_314 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_314 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_6659_1_314 e)

private theorem ec23643_6659_1_320 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_314 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_314 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_314 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_6659_1_314 e)

private theorem ec23643_6659_1_321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_314 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_314 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_314 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_6659_1_314 e)

private theorem ec23643_6659_1_322 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_314 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_314 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_6659_1_314 e)

private theorem ec23643_6659_1_323 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_314 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_314 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_6659_1_314 e)

private theorem ec23643_6659_1_337 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_6659_1_14 ec23643_6659_1_203 ec23643_6659_1_11 ec23643_6659_1_63 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec23643_6659_1_14 ec23643_6659_1_203 ec23643_6659_1_11 ec23643_6659_1_134 ec23643_6659_1_63 ec23643_6659_1_227

private theorem ec23643_6659_1_352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_6659_1_34 (ec23643_6659_1_269 e) ec23643_6659_1_19 (ec23643_6659_1_159 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_6659_1_278 e ec23643_6659_1_19 (ec23643_6659_1_163 e) (ec23643_6659_1_159 e) (ec23643_6659_1_281 e)

private theorem ec23643_6659_1_375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_6659_1_34 (ec23643_6659_1_269 e) ec23643_6659_1_0 ec23643_6659_1_66 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_6659_1_278 e ec23643_6659_1_0 (ec23643_6659_1_44 e) ec23643_6659_1_66 (ec23643_6659_1_352 e)

private theorem ec23643_6659_1_377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_6659_1_48 (ec23643_6659_1_302 e) ec23643_6659_1_29 ec23643_6659_1_256 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_6659_1_312 e ec23643_6659_1_29 (ec23643_6659_1_163 e) ec23643_6659_1_256 (ec23643_6659_1_316 e)

private theorem ec23643_6659_1_394 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_6659_1_48 (ec23643_6659_1_302 e) ec23643_6659_1_20 ec23643_6659_1_160 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_6659_1_312 e ec23643_6659_1_20 ec23643_6659_1_134 ec23643_6659_1_160 (ec23643_6659_1_377 e)

private theorem ec23643_6659_1_402 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_6659_1_48 (ec23643_6659_1_302 e) ec23643_6659_1_4 ec23643_6659_1_60 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_6659_1_312 e ec23643_6659_1_4 ec23643_6659_1_42 ec23643_6659_1_60 (ec23643_6659_1_394 e)

private theorem ec23643_6659_1_406 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec23643_6659_1_48 (ec23643_6659_1_302 e)) ec23643_6659_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_6659_1_48 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_6659_1_315 e (nat_lit 1) ec23643_6659_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640)) (ec23643_6659_1_402 e)

private theorem ec23643_6659_1_407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w) ec23643_6659_1_176 (ec23643_6659_1_405 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w)

private theorem ec23643_6659_1_408 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 362676270144862855760445360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 362676270144862855760445360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 362676270144862855760445360) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w)

private theorem ec23643_6659_1_409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 362676270144862855760445360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 362676270144862855760445360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 362676270144862855760445360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_6659_1_176 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w)

private theorem ec23643_6659_1_410 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 362676270144862855760445360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 362676270144862855760445360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 362676270144862855760445360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_6659_1_176 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w)

private theorem ec23643_6659_1_413 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_411 e w) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_411 e w) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_411 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_6659_1_411 e w)

private theorem ec23643_6659_1_414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_411 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_411 e w) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_411 e w) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_6659_1_411 e w)

private theorem ec23643_6659_1_415 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_411 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_411 e w) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_411 e w) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec23643_6659_1_411 e w)

private theorem ec23643_6659_1_416 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_411 e w) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_411 e w) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_411 e w) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_6659_1_411 e w)

private theorem ec23643_6659_1_418 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_411 e w) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_411 e w) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_6659_1_411 e w)

private theorem ec23643_6659_1_419 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_411 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_411 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_6659_1_411 e w)

private theorem ec23643_6659_1_429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w) ec23643_6659_1_172 (ec23643_6659_1_403 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_408 e w ec23643_6659_1_172 (ec23643_6659_1_239 e w) (ec23643_6659_1_403 e w) (ec23643_6659_1_407 e w)

private theorem ec23643_6659_1_435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w) ec23643_6659_1_165 (ec23643_6659_1_401 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_408 e w ec23643_6659_1_165 (ec23643_6659_1_164 e) (ec23643_6659_1_401 e w) (ec23643_6659_1_429 e w)

private theorem ec23643_6659_1_437 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w) ec23643_6659_1_146 (ec23643_6659_1_397 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_408 e w ec23643_6659_1_146 (ec23643_6659_1_150 e) (ec23643_6659_1_397 e w) (ec23643_6659_1_435 e w)

private theorem ec23643_6659_1_439 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w)) (ec23643_6659_1_151 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_6659_1_176 ec23643_6659_1_131) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_409 e w ec23643_6659_1_131 (ec23643_6659_1_151 e) (ec23643_6659_1_393 e w) (ec23643_6659_1_437 e w)

private theorem ec23643_6659_1_440 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w) ec23643_6659_1_131 (ec23643_6659_1_393 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_408 e w ec23643_6659_1_131 (ec23643_6659_1_151 e) (ec23643_6659_1_393 e w) (ec23643_6659_1_437 e w)

private theorem ec23643_6659_1_441 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w) ec23643_6659_1_116 (ec23643_6659_1_380 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_408 e w ec23643_6659_1_116 (ec23643_6659_1_170 e) (ec23643_6659_1_380 e w) (ec23643_6659_1_440 e w)

private theorem ec23643_6659_1_442 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w) ec23643_6659_1_108 (ec23643_6659_1_378 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_408 e w ec23643_6659_1_108 (ec23643_6659_1_231 e w) (ec23643_6659_1_378 e w) (ec23643_6659_1_441 e w)

private theorem ec23643_6659_1_445 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w) ec23643_6659_1_94 (ec23643_6659_1_374 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_408 e w ec23643_6659_1_94 (ec23643_6659_1_169 e) (ec23643_6659_1_374 e w) (ec23643_6659_1_442 e w)

private theorem ec23643_6659_1_446 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w) ec23643_6659_1_79 (ec23643_6659_1_370 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_408 e w ec23643_6659_1_79 (ec23643_6659_1_88 e w) (ec23643_6659_1_370 e w) (ec23643_6659_1_445 e w)

private theorem ec23643_6659_1_448 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w) ec23643_6659_1_69 (ec23643_6659_1_366 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_408 e w ec23643_6659_1_69 (ec23643_6659_1_44 e) (ec23643_6659_1_366 e w) (ec23643_6659_1_446 e w)

private theorem ec23643_6659_1_451 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec23643_6659_1_187 (ec23643_6659_1_163 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 14640) ec23643_6659_1_48 (ec23643_6659_1_302 e) (Nat.add ec23643_6659_1_262 ec23643_6659_1_251) ec23643_6659_1_187 (ec23643_6659_1_163 e) (Nat.add ec23643_6659_1_83 ec23643_6659_1_110) (ec23643_6659_1_58 ec23643_6659_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_6659_1_314 e) ec23643_6659_1_42 ec23643_6659_1_155 ec23643_6659_1_83 ec23643_6659_1_110 (ec23643_6659_1_315 e ec23643_6659_1_4 ec23643_6659_1_42 ec23643_6659_1_60 (ec23643_6659_1_394 e)) (ec23643_6659_1_323 e ec23643_6659_1_134 ec23643_6659_1_91 (nat_lit 64) (ec23643_6659_1_315 e ec23643_6659_1_20 ec23643_6659_1_134 ec23643_6659_1_160 (ec23643_6659_1_377 e)))) (ec23643_6659_1_317 e ec23643_6659_1_29 (ec23643_6659_1_163 e) ec23643_6659_1_256 (ec23643_6659_1_316 e)) (nat_lit 9) ((by decide +kernel)) (ec23643_6659_1_321 e ec23643_6659_1_262 ec23643_6659_1_251 Bool.true Bool.true (ec23643_6659_1_321 e ec23643_6659_1_114 ec23643_6659_1_196 Bool.false Bool.true (ec23643_6659_1_322 e ec23643_6659_1_96 Bool.false (nat_lit 9) (ec23643_6659_1_319 e ec23643_6659_1_42 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_6659_1_82 (nat_lit 0) (ec23643_6659_1_317 e ec23643_6659_1_4 ec23643_6659_1_42 ec23643_6659_1_60 (ec23643_6659_1_394 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec23643_6659_1_314 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec23643_6659_1_42 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))) (ec23643_6659_1_322 e ec23643_6659_1_184 Bool.true (nat_lit 63) (ec23643_6659_1_320 e ec23643_6659_1_153 ec23643_6659_1_43 ec23643_6659_1_104 ec23643_6659_1_81 (ec23643_6659_1_318 e ec23643_6659_1_134 ec23643_6659_1_92 (nat_lit 10) (ec23643_6659_1_317 e ec23643_6659_1_20 ec23643_6659_1_134 ec23643_6659_1_160 (ec23643_6659_1_377 e))) (ec23643_6659_1_323 e ec23643_6659_1_25 ec23643_6659_1_70 (nat_lit 7) (ec23643_6659_1_406 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec23643_6659_1_14 ec23643_6659_1_203 (Nat.add ec23643_6659_1_67 ec23643_6659_1_50) ec23643_6659_1_153 ec23643_6659_1_43 (Nat.mul (nat_lit 10) ec23643_6659_1_53) (Nat.mul (nat_lit 7) ec23643_6659_1_31) (ec23643_6659_1_237 ec23643_6659_1_134 ec23643_6659_1_53 (nat_lit 10) (ec23643_6659_1_226 ec23643_6659_1_11 ec23643_6659_1_134 ec23643_6659_1_63 ec23643_6659_1_227)) (ec23643_6659_1_234 ec23643_6659_1_25 ec23643_6659_1_31 (nat_lit 7) (ec23643_6659_1_225 (nat_lit 1) ec23643_6659_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec23643_6659_1_337)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec23643_6659_1_228 ec23643_6659_1_149 ec23643_6659_1_38 ec23643_6659_1_67 ec23643_6659_1_50 (ec23643_6659_1_234 ec23643_6659_1_134 ec23643_6659_1_51 (nat_lit 100) (ec23643_6659_1_225 ec23643_6659_1_11 ec23643_6659_1_134 ec23643_6659_1_63 ec23643_6659_1_227)) (ec23643_6659_1_237 ec23643_6659_1_25 ec23643_6659_1_28 (nat_lit 70) (ec23643_6659_1_226 (nat_lit 1) ec23643_6659_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec23643_6659_1_337)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))))) (ec23643_6659_1_321 e ec23643_6659_1_195 ec23643_6659_1_98 Bool.false Bool.true (ec23643_6659_1_322 e ec23643_6659_1_183 Bool.false (nat_lit 9) (ec23643_6659_1_319 e ec23643_6659_1_39 (ec23643_6659_1_163 e) ec23643_6659_1_80 ec23643_6659_1_106 (ec23643_6659_1_318 e ec23643_6659_1_25 ec23643_6659_1_61 (nat_lit 300) (ec23643_6659_1_317 e (nat_lit 1) ec23643_6659_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640)) (ec23643_6659_1_402 e))) (ec23643_6659_1_315 e ec23643_6659_1_29 (ec23643_6659_1_163 e) ec23643_6659_1_256 (ec23643_6659_1_316 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 1216) ec23643_6659_1_34 (ec23643_6659_1_269 e) (Nat.add ec23643_6659_1_171 ec23643_6659_1_175) ec23643_6659_1_39 (ec23643_6659_1_163 e) (Nat.mul (nat_lit 300) ec23643_6659_1_52) (ec23643_6659_1_41 ec23643_6659_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_6659_1_280 e) ec23643_6659_1_25 ec23643_6659_1_52 (nat_lit 300) (ec23643_6659_1_279 e (nat_lit 1) ec23643_6659_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216)) (ec23643_6659_1_375 e))) (ec23643_6659_1_277 e ec23643_6659_1_19 (ec23643_6659_1_163 e) (ec23643_6659_1_159 e) (ec23643_6659_1_281 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_6659_1_280 e) ec23643_6659_1_171 ec23643_6659_1_175 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_6659_1_280 e) ec23643_6659_1_147 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_6659_1_280 e) ec23643_6659_1_36 (ec23643_6659_1_44 e) ec23643_6659_1_72 ec23643_6659_1_71 (ec23643_6659_1_282 e ec23643_6659_1_25 ec23643_6659_1_54 (nat_lit 100) (ec23643_6659_1_277 e (nat_lit 1) ec23643_6659_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216)) (ec23643_6659_1_375 e))) (ec23643_6659_1_279 e ec23643_6659_1_0 (ec23643_6659_1_44 e) ec23643_6659_1_66 (ec23643_6659_1_352 e)) (ec23643_6659_1_55 ec23643_6659_1_142 (ec23643_6659_1_44 e) (ec23643_6659_1_55 ec23643_6659_1_125 ec23643_6659_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec23643_6659_1_125 ec23643_6659_1_36 ec23643_6659_1_181) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec23643_6659_1_142 ec23643_6659_1_125 ec23643_6659_1_129)) (ec23643_6659_1_255 e ec_h0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_6659_1_280 e) (ec23643_6659_1_56 e) (ec23643_6659_1_163 e) ec23643_6659_1_77 ec23643_6659_1_86 (ec23643_6659_1_282 e (ec23643_6659_1_44 e) ec23643_6659_1_68 (nat_lit 3) (ec23643_6659_1_277 e ec23643_6659_1_0 (ec23643_6659_1_44 e) ec23643_6659_1_66 (ec23643_6659_1_352 e))) (ec23643_6659_1_279 e ec23643_6659_1_19 (ec23643_6659_1_163 e) (ec23643_6659_1_159 e) (ec23643_6659_1_281 e)) (ec23643_6659_1_112 e)))))) (ec23643_6659_1_322 e ec23643_6659_1_84 Bool.true (nat_lit 2551) (ec23643_6659_1_320 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_6659_1_25 (nat_lit 0) ec23643_6659_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_6659_1_314 e)) (ec23643_6659_1_406 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec23643_6659_1_454 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_6659_1_151 e) ec23643_6659_1_45 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_6659_1_151 e) ec23643_6659_1_45) (ec23643_6659_1_163 e) ec23643_6659_1_187 (ec23643_6659_1_16 (nat_lit 64) (ec23643_6659_1_151 e) ec23643_6659_1_25 ((ec23643_6659_1_100 e).1 (ec23643_6659_1_254 e ec_h0))) (ec23643_6659_1_451 e ec_h0)

private theorem ec23643_6659_1_455 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec23643_6659_1_45 (ec23643_6659_1_151 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec23643_6659_1_151 e) ec23643_6659_1_45 (ec23643_6659_1_454 e ec_h0)

private theorem ec23643_6659_1_456 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w) ec23643_6659_1_49 (ec23643_6659_1_349 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_408 e w ec23643_6659_1_49 (ec23643_6659_1_233 e w) (ec23643_6659_1_349 e w) (ec23643_6659_1_448 e w)

private theorem ec23643_6659_1_457 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w)) (ec23643_6659_1_233 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_6659_1_176 ec23643_6659_1_49) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_409 e w ec23643_6659_1_49 (ec23643_6659_1_233 e w) (ec23643_6659_1_349 e w) (ec23643_6659_1_448 e w)

private theorem ec23643_6659_1_462 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w)) (ec23643_6659_1_166 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_6659_1_176 ec23643_6659_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_409 e w ec23643_6659_1_27 (ec23643_6659_1_166 e) (ec23643_6659_1_334 e w) (ec23643_6659_1_456 e w)

private theorem ec23643_6659_1_464 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w) ec23643_6659_1_27 (ec23643_6659_1_334 e w) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_408 e w ec23643_6659_1_27 (ec23643_6659_1_166 e) (ec23643_6659_1_334 e w) (ec23643_6659_1_456 e w)

private theorem ec23643_6659_1_473 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_6659_1_292 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_6659_1_176 ec23643_6659_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_410 e w ec23643_6659_1_18 (ec23643_6659_1_292 e w) ec23643_6659_1_207 (ec23643_6659_1_464 e w)

private theorem ec23643_6659_1_475 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w) ec23643_6659_1_18 ec23643_6659_1_207 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_408 e w ec23643_6659_1_18 (ec23643_6659_1_292 e w) ec23643_6659_1_207 (ec23643_6659_1_464 e w)

private theorem ec23643_6659_1_476 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_411 e w) (ec23643_6659_1_233 e w) ec23643_6659_1_211 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_411 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_6659_1_166 e) (ec23643_6659_1_233 e w)) (Nat.add ec23643_6659_1_204 ec23643_6659_1_211) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_413 e w (ec23643_6659_1_166 e) (ec23643_6659_1_233 e w) ec23643_6659_1_204 ec23643_6659_1_211 (ec23643_6659_1_462 e w)

private theorem ec23643_6659_1_478 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w) ec23643_6659_1_1 ec23643_6659_1_62 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_408 e w ec23643_6659_1_1 ec23643_6659_1_134 ec23643_6659_1_62 (ec23643_6659_1_475 e w)

private theorem ec23643_6659_1_481 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_411 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_6659_1_166 e) (ec23643_6659_1_233 e w)) ec23643_6659_1_293 → @Eq Real (ec23643_6659_1_292 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_6659_1_166 e) (ec23643_6659_1_233 e w)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_411 e w) (Nat.add ec23643_6659_1_197 ec23643_6659_1_293) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_415 e w (ec23643_6659_1_292 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_6659_1_166 e) (ec23643_6659_1_233 e w)) ec23643_6659_1_197 ec23643_6659_1_293 (ec23643_6659_1_473 e w)

private theorem ec23643_6659_1_483 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 362676270144862855760445360) ec23643_6659_1_176 (ec23643_6659_1_405 e w)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_6659_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_6659_1_176 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_410 e w (nat_lit 1) ec23643_6659_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 362676270144862855760445360)) (ec23643_6659_1_478 e w)

private theorem ec23643_6659_1_488 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_411 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec23643_6659_1_25)) (Nat.mul (nat_lit 18446744073709551616) ec23643_6659_1_185) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_419 e w ec23643_6659_1_25 ec23643_6659_1_185 (nat_lit 18446744073709551616) (ec23643_6659_1_483 e w)

private theorem ec23643_6659_1_498 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_411 e w) (ec23643_6659_1_151 e) ec23643_6659_1_252 → @LT.lt Real Real.instLT ec23643_6659_1_45 (ec23643_6659_1_151 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_411 e w) (Nat.add ec23643_6659_1_190 ec23643_6659_1_252) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_414 e w ec23643_6659_1_45 (ec23643_6659_1_151 e) ec23643_6659_1_190 ec23643_6659_1_252 (ec23643_6659_1_488 e w)

private theorem ec23643_6659_1_511 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @LT.lt Real Real.instLT ec23643_6659_1_45 (ec23643_6659_1_151 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_411 e w) (Nat.add ec23643_6659_1_190 ec23643_6659_1_252) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_498 e w (ec23643_6659_1_439 e w)

private theorem ec23643_6659_1_515 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_6659_1_411 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_6659_1_166 e) (ec23643_6659_1_233 e w)) (Nat.add ec23643_6659_1_204 ec23643_6659_1_211) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_476 e w (ec23643_6659_1_457 e w)

private theorem ec23643_6659_1_533 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_411 e w) (Nat.add ec23643_6659_1_190 ec23643_6659_1_252) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_6659_1_511 e w (ec23643_6659_1_455 e ec_h0)

private theorem ec23643_6659_1_535 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_411 e w) (Nat.mul (Nat.succ (nat_lit 4915179)) ec23643_6659_1_301) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_6659_1_418 e w ec23643_6659_1_301 Bool.true (nat_lit 4915179) (ec23643_6659_1_533 e w ec_h0)

private theorem ec23643_6659_1_536 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), @Eq Real (ec23643_6659_1_292 e w) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_6659_1_166 e) (ec23643_6659_1_233 e w)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_411 e w) (Nat.add ec23643_6659_1_197 ec23643_6659_1_293) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) ↦ ec23643_6659_1_481 e w (ec23643_6659_1_515 e w)

private theorem ec23643_6659_1_537 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real (@Preorder.toLT Real Real.instPreorder) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Transcendence.Mobile.World.H (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) w) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_411 e w) (Nat.add ec23643_6659_1_197 ec23643_6659_1_293) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hpos : @LT.lt Real (@Preorder.toLT Real Real.instPreorder) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Transcendence.Mobile.World.H (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) w)) ↦ ec23643_6659_1_536 e w ((ec23643_6659_1_283 e w).2.2.2.2.2.2.2.2.2.2.1 ((ec23643_6659_1_283 e w).1 ((ec23643_6659_1_101 e).1 (ec23643_6659_1_254 e ec_h0)) (ec23643_6659_1_276 e w hpos)))

private theorem ec23643_6659_1_538 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real (@Preorder.toLT Real Real.instPreorder) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Transcendence.Mobile.World.H (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) w) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_411 e w) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_6659_1_332) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hpos : @LT.lt Real (@Preorder.toLT Real Real.instPreorder) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Transcendence.Mobile.World.H (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) w)) ↦ ec23643_6659_1_418 e w ec23643_6659_1_332 Bool.false (nat_lit 1638399) (ec23643_6659_1_537 e w ec_h0 hpos)

private theorem ec23643_6659_1_539 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real (@Preorder.toLT Real Real.instPreorder) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Transcendence.Mobile.World.H (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) w) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_411 e w) ec23643_6659_1_304 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_411 e w) (Nat.add ec23643_6659_1_333 ec23643_6659_1_304) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hpos : @LT.lt Real (@Preorder.toLT Real Real.instPreorder) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Transcendence.Mobile.World.H (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) w)) ↦ ec23643_6659_1_416 e w ec23643_6659_1_333 ec23643_6659_1_304 Bool.false Bool.true (ec23643_6659_1_538 e w ec_h0 hpos)

private theorem ec23643_6659_1_543 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real (@Preorder.toLT Real Real.instPreorder) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Transcendence.Mobile.World.H (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) w) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_411 e w) (Nat.add ec23643_6659_1_333 ec23643_6659_1_304) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hpos : @LT.lt Real (@Preorder.toLT Real Real.instPreorder) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Transcendence.Mobile.World.H (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) w)) ↦ ec23643_6659_1_539 e w ec_h0 hpos (ec23643_6659_1_535 e w ec_h0)

private theorem ec23643_6659_1_545_s841_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real (@Preorder.toLT Real Real.instPreorder) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Transcendence.Mobile.World.H (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) w) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_411 e w) ec23643_6659_1_371 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_6659_1_411 e w) (Nat.add ec23643_6659_1_355 ec23643_6659_1_371) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (w : OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData e) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (hpos : @LT.lt Real (@Preorder.toLT Real Real.instPreorder) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Transcendence.Mobile.World.H (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.decB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) w)) ↦ ec23643_6659_1_416 e w ec23643_6659_1_355 ec23643_6659_1_371 Bool.true Bool.true (ec23643_6659_1_543 e w ec_h0 hpos)

/-! ## The mobile obstruction -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_6659_1_545_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_6659_1_545_s841_oai
