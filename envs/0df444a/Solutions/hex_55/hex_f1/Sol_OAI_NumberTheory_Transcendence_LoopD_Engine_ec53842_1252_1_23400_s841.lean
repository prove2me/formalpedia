-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23400_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:43:42.373318+00:00
-- url     : https://prove2.me/submissions/ea6c3ee2-4b3c-430c-bb02-ea4e1038fc39

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Definitions.hex_87.hex_a7.Def_OAIQ841OZ011
import Definitions.hex_f0.hex_3e.Def_OAIQ841OZ025
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_64.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s841
import Theorems.hex_8f.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s841
import Theorems.hex_0a.hex_32.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s841
import Theorems.hex_36.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_s841
import Theorems.hex_55.hex_bb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_s841
import Theorems.hex_d9.hex_4d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s841
import Theorems.hex_4a.hex_00.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_s841
import Theorems.hex_ca.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s841
import Theorems.hex_66.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_8b.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_5b.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_s841
import Theorems.hex_7a.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_2d.hex_64.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_20120_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

theorem L_neg (b : Bool) (x : ℝ) : L b (-x) = L b x := by rw [L_eq, L_eq, Real.log_neg_eq_log]

private theorem L_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    L b (x * y) = L b x + L b y := by simp [L_eq, Real.log_mul hx hy, add_div]

local infixl:65 " +ₗ " => RealTerm.add

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem left (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (x * y) y s n d := by
  unfold Scale at *; rw [h]; cases s <;> simp [sgn]

private theorem pos {n d : Nat} (h : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    0 < (n : ℝ) ∧ 0 < (d : ℝ) :=
  ⟨Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).1),
   Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).2)⟩

private theorem Lsign (s : Bool) (x : ℝ) : L b (sgn s x) = L b x := by
  cases s <;> simp [sgn, L_neg]

theorem lift (b : Bool) (z x : ℝ) (s : Bool) (n d : Nat) (h : Scale z x s n d)
    (p : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    (0 < x → L b z = L b x +ₗ K b n d) ∧
    (x < 0 → L b z = L b x +ₗ K b n d) := by
  unfold Scale at h
  rw [h, Lsign, RealTerm.add, add_comm (L b x)]
  have u := (div_pos (pos p).1 (pos p).2).ne'
  exact ⟨fun hx => L_mul u hx.ne', fun hx => L_mul u hx.ne⟩

end Scale

end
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
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar bookkeeping for LoopD

Uses the shared `scl` tactic to verify the rather generous scale choices.
-/

namespace OAI.NumberTheory.Transcendence.LoopD

open Mobile PolyAction MixedTate.Kalman Filter

namespace Engine

private theorem ec53842_1252_1_910 :
    ∀ (y : Real), @LE.le Real Real.instLE ec53842_1252_1_576 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_576 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec53842_1252_1_576

private theorem ec53842_1252_1_976 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 → @LE.le Real Real.instLE ec53842_1252_1_576 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576

private theorem ec53842_1252_1_11983 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11923 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11923 s))) (ec53842_1252_1_11923 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_1252_1_11923 s)

private theorem ec53842_1252_1_12059 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11923 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11983 s).1

private theorem ec53842_1252_1_12293 :
    ∀ (s : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_11970 s)

private theorem ec53842_1252_1_19684 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_12293 s B

private theorem ec53842_1252_1_19766 :
    ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) :=
  fun (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_910 B hB OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec53842_1252_1_19786 :
    ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_976 B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 hB

private theorem ec53842_1252_1_20044 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19684 s B).1 (ec53842_1252_1_12059 s) (ec53842_1252_1_19786 B hB)

private theorem ec53842_1252_1_20051 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_888 (ec53842_1252_1_19703 s B)) (ec53842_1252_1_19703 s B) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53842_1252_1_888 (ec53842_1252_1_19703 s B) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec53842_1252_1_20537 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19775 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec53842_1252_1_19775 s B) (ec53842_1252_1_19703 s B) Bool.false (nat_lit 2) (nat_lit 1) (ec53842_1252_1_20051 s B) (@Eq.refl Bool Bool.true)).1 (ec53842_1252_1_20044 s B hB)

private theorem ec53842_1252_1_21158 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83369143549551913809252967399098625141191480000) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83369143549551913809252967399098625141191480000) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6931 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21159 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83369143549551913809252967399098625141191480000) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83369143549551913809252967399098625141191480000) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21160 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21161 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83369143549551913809252967399098625141191480000) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83369143549551913809252967399098625141191480000) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6931 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21164 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add k_1 l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_21162 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21165 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_21162 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21166 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_21162 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21167 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_21162 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21168 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_21162 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21170 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_21162 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21172 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_21162 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21173 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_21162 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21174 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_21162 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21181 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) ec53842_1252_1_576 ec53842_1252_1_7029 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_7029) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21174 ι ec_h0 C c k d s B ec53842_1252_1_576 ec53842_1252_1_7029

private theorem ec53842_1252_1_21445 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_6778 (ec53842_1252_1_21128 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_6778 ec53842_1252_1_3009 (ec53842_1252_1_21128 ι ec_h0 C c k d s B) (ec53842_1252_1_21160 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21493 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_6703 (ec53842_1252_1_21108 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_6703 (ec53842_1252_1_12466 s) (ec53842_1252_1_21108 ι ec_h0 C c k d s B) (ec53842_1252_1_21445 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21535 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_6573 (ec53842_1252_1_21088 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_6573 (ec53842_1252_1_12000 s) (ec53842_1252_1_21088 ι ec_h0 C c k d s B) (ec53842_1252_1_21493 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21568 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_6445 (ec53842_1252_1_21040 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_6445 (ec53842_1252_1_12128 s) (ec53842_1252_1_21040 ι ec_h0 C c k d s B) (ec53842_1252_1_21535 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21596 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_6313 (ec53842_1252_1_20985 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_6313 (ec53842_1252_1_12121 s) (ec53842_1252_1_20985 ι ec_h0 C c k d s B) (ec53842_1252_1_21568 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21629 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_6202 (ec53842_1252_1_20966 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_6202 (ec53842_1252_1_19812 ι ec_h0 d s) (ec53842_1252_1_20966 ι ec_h0 C c k d s B) (ec53842_1252_1_21596 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21658 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_6136 (ec53842_1252_1_20913 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_6136 (ec53842_1252_1_19788 ι ec_h0 d) (ec53842_1252_1_20913 ι ec_h0 C c k d s B) (ec53842_1252_1_21629 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21692 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_5978 (ec53842_1252_1_20888 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_5978 (ec53842_1252_1_19854 ι ec_h0 d s) (ec53842_1252_1_20888 ι ec_h0 C c k d s B) (ec53842_1252_1_21658 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21717 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_5823 (ec53842_1252_1_20866 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_5823 (ec53842_1252_1_19764 ι ec_h0 d) (ec53842_1252_1_20866 ι ec_h0 C c k d s B) (ec53842_1252_1_21692 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21735 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_5711 (ec53842_1252_1_20833 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_5711 (ec53842_1252_1_11878 s) (ec53842_1252_1_20833 ι ec_h0 C c k d s B) (ec53842_1252_1_21717 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21758 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_5493 (ec53842_1252_1_20784 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_5493 (ec53842_1252_1_19861 ι ec_h0 d s) (ec53842_1252_1_20784 ι ec_h0 C c k d s B) (ec53842_1252_1_21735 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21772 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_5406 (ec53842_1252_1_20739 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_5406 (ec53842_1252_1_19781 ι ec_h0 d) (ec53842_1252_1_20739 ι ec_h0 C c k d s B) (ec53842_1252_1_21758 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21786 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_5253 (ec53842_1252_1_20697 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_5253 (ec53842_1252_1_11923 s) (ec53842_1252_1_20697 ι ec_h0 C c k d s B) (ec53842_1252_1_21772 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21807 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_5120 (ec53842_1252_1_20669 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_5120 (ec53842_1252_1_19836 ι ec_h0 d s) (ec53842_1252_1_20669 ι ec_h0 C c k d s B) (ec53842_1252_1_21786 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21823 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_4980 (ec53842_1252_1_20614 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_4980 (ec53842_1252_1_19880 s B) (ec53842_1252_1_20614 ι ec_h0 C c k d s B) (ec53842_1252_1_21807 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21835 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_4777 (ec53842_1252_1_20572 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_4777 (ec53842_1252_1_19818 ι ec_h0 d s) (ec53842_1252_1_20572 ι ec_h0 C c k d s B) (ec53842_1252_1_21823 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21852 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_4614 (ec53842_1252_1_20518 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_4614 (ec53842_1252_1_19803 ι ec_h0 d s) (ec53842_1252_1_20518 ι ec_h0 C c k d s B) (ec53842_1252_1_21835 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21864 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_4395 (ec53842_1252_1_20422 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_4395 (ec53842_1252_1_19754 B) (ec53842_1252_1_20422 ι ec_h0 C c k d s B) (ec53842_1252_1_21852 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21876 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_4316 (ec53842_1252_1_20358 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_4316 (ec53842_1252_1_12272 s) (ec53842_1252_1_20358 ι ec_h0 C c k d s B) (ec53842_1252_1_21864 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21890 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_4006 (ec53842_1252_1_20256 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_4006 ec53842_1252_1_327 (ec53842_1252_1_20256 ι ec_h0 C c k d s B) (ec53842_1252_1_21876 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21902 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_3896 (ec53842_1252_1_19960 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_3896 (ec53842_1252_1_19811 s B) (ec53842_1252_1_19960 ι ec_h0 C c k d s) (ec53842_1252_1_21890 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21914 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_3679 (ec53842_1252_1_19990 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_3679 (ec53842_1252_1_19868 ι ec_h0 d s) (ec53842_1252_1_19990 ι ec_h0 C c k d s) (ec53842_1252_1_21902 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21922 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_3535 (ec53842_1252_1_19981 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_3535 (ec53842_1252_1_19888 ι ec_h0 C c d) (ec53842_1252_1_19981 ι ec_h0 C c k d s) (ec53842_1252_1_21914 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21932 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_3212 (ec53842_1252_1_19991 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_3212 (ec53842_1252_1_19851 ι ec_h0 d s) (ec53842_1252_1_19991 ι ec_h0 C c k d s) (ec53842_1252_1_21922 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21939 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_2991 (ec53842_1252_1_19987 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_2991 (ec53842_1252_1_19887 ι ec_h0 C c d) (ec53842_1252_1_19987 ι ec_h0 C c k d s) (ec53842_1252_1_21932 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21948 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_2856 (ec53842_1252_1_19975 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_2856 (ec53842_1252_1_19895 ι ec_h0 C c d) (ec53842_1252_1_19975 ι ec_h0 C c k d s) (ec53842_1252_1_21939 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21955 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_2591 (ec53842_1252_1_19961 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_2591 (ec53842_1252_1_12169 k) (ec53842_1252_1_19961 ι ec_h0 C c k d s) (ec53842_1252_1_21948 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21962 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_2482 (ec53842_1252_1_19919 ι ec_h0 C c d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_2482 (ec53842_1252_1_11895 k) (ec53842_1252_1_19919 ι ec_h0 C c d s) (ec53842_1252_1_21955 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21967 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_2307 (ec53842_1252_1_19929 ι ec_h0 C c d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_2307 (ec53842_1252_1_12247 s) (ec53842_1252_1_19929 ι ec_h0 C c d s) (ec53842_1252_1_21962 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21969 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_2098 (ec53842_1252_1_19933 ι ec_h0 C c d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_2098 (ec53842_1252_1_19782 ι ec_h0 d) (ec53842_1252_1_19933 ι ec_h0 C c d s) (ec53842_1252_1_21967 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21977 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_1455 (ec53842_1252_1_13609 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_1455 (ec53842_1252_1_19913 ι ec_h0 C c d) (ec53842_1252_1_13609 s) (ec53842_1252_1_21969 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21981 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_1005 (ec53842_1252_1_13289 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_1005 (ec53842_1252_1_239 s) (ec53842_1252_1_13289 s) (ec53842_1252_1_21977 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21986 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_727 (ec53842_1252_1_13027 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_727 ec53842_1252_1_2813 (ec53842_1252_1_13027 s) (ec53842_1252_1_21981 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21990 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6931 ec53842_1252_1_367) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21158 ι ec_h0 C c k d s B ec53842_1252_1_367 ec53842_1252_1_984 (ec53842_1252_1_12635 s) (ec53842_1252_1_21986 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21991 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_367 (ec53842_1252_1_12635 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_367 ec53842_1252_1_984 (ec53842_1252_1_12635 s) (ec53842_1252_1_21986 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21996 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_105 ec53842_1252_1_1503 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_105 (ec53842_1252_1_12207 s) ec53842_1252_1_1503 (ec53842_1252_1_21991 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21997 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6931 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21161 ι ec_h0 C c k d s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83369143549551913809252967399098625141191480000)) (ec53842_1252_1_21996 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22001 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_7029) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21181 ι ec_h0 C c k d s B (nat_lit 1048576) (ec53842_1252_1_21997 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22232 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @LE.le Real Real.instLE ec53842_1252_1_984 (ec53842_1252_1_19754 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_7289 ec53842_1252_1_8543) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21168 ι ec_h0 C c k d s B ec53842_1252_1_984 (ec53842_1252_1_19754 B) ec53842_1252_1_7289 ec53842_1252_1_8543 (ec53842_1252_1_21990 ι ec_h0 C c k d s B) (ec53842_1252_1_21161 ι ec_h0 C c k d s B ec53842_1252_1_4395 (ec53842_1252_1_19754 B) (ec53842_1252_1_20422 ι ec_h0 C c k d s B) (ec53842_1252_1_21852 ι ec_h0 C c k d s B))

private theorem ec53842_1252_1_22233 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_7289 ec53842_1252_1_8543) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_22232 ι ec_h0 C c k d s B (ec53842_1252_1_19766 B hB)

private theorem ec53842_1252_1_22252 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.mul (Nat.succ (nat_lit 3758094745599)) ec53842_1252_1_10010) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21167 ι ec_h0 C c k d s B ec53842_1252_1_10010 Bool.false (nat_lit 3758094745599) (ec53842_1252_1_22233 ι ec_h0 C c k d s B hB)

private theorem ec53842_1252_1_22278 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) ec53842_1252_1_10730 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_10057 ec53842_1252_1_10730) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21173 ι ec_h0 C c k d s B ec53842_1252_1_10057 ec53842_1252_1_10730 Bool.false Bool.true (ec53842_1252_1_22252 ι ec_h0 C c k d s B hB)

private theorem ec53842_1252_1_22445 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19895 ι ec_h0 C c d) ec53842_1252_1_965) (Nat.add ec53842_1252_1_7959 ec53842_1252_1_7170) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21166 ι ec_h0 C c k d s B (ec53842_1252_1_19895 ι ec_h0 C c d) ec53842_1252_1_965 ec53842_1252_1_7959 ec53842_1252_1_7170 (ec53842_1252_1_21161 ι ec_h0 C c k d s B ec53842_1252_1_2856 (ec53842_1252_1_19895 ι ec_h0 C c d) (ec53842_1252_1_19975 ι ec_h0 C c k d s) (ec53842_1252_1_21939 ι ec_h0 C c k d s B)) (ec53842_1252_1_22001 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22508 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @Eq Real (ec53842_1252_1_19880 s B) (ec53842_1252_1_19936 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_10262 ec53842_1252_1_8686) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21170 ι ec_h0 C c k d s B (ec53842_1252_1_19936 s B) (ec53842_1252_1_19880 s B) ec53842_1252_1_10262 ec53842_1252_1_8686 (ec53842_1252_1_21172 ι ec_h0 C c k d s B (ec53842_1252_1_19811 s B) ec53842_1252_1_327 ec53842_1252_1_8325 ec53842_1252_1_8408 (ec53842_1252_1_21158 ι ec_h0 C c k d s B ec53842_1252_1_3896 (ec53842_1252_1_19811 s B) (ec53842_1252_1_19960 ι ec_h0 C c k d s) (ec53842_1252_1_21890 ι ec_h0 C c k d s B)) (ec53842_1252_1_21158 ι ec_h0 C c k d s B ec53842_1252_1_4006 ec53842_1252_1_327 (ec53842_1252_1_20256 ι ec_h0 C c k d s B) (ec53842_1252_1_21876 ι ec_h0 C c k d s B))) (ec53842_1252_1_21161 ι ec_h0 C c k d s B ec53842_1252_1_4980 (ec53842_1252_1_19880 s B) (ec53842_1252_1_20614 ι ec_h0 C c k d s B) (ec53842_1252_1_21807 ι ec_h0 C c k d s B))

private theorem ec53842_1252_1_22513 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_10262 ec53842_1252_1_8686) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_22508 ι ec_h0 C c k d s B (ec53842_1252_1_20537 s B hB)

private theorem ec53842_1252_1_22520 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.mul (Nat.succ (nat_lit 3758094745599)) ec53842_1252_1_10945) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21167 ι ec_h0 C c k d s B ec53842_1252_1_10945 Bool.false (nat_lit 3758094745599) (ec53842_1252_1_22513 ι ec_h0 C c k d s B hB)

private theorem ec53842_1252_1_22535 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) ec53842_1252_1_10341 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_10954 ec53842_1252_1_10341) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21173 ι ec_h0 C c k d s B ec53842_1252_1_10954 ec53842_1252_1_10341 Bool.false Bool.false (ec53842_1252_1_22520 ι ec_h0 C c k d s B hB)

private theorem ec53842_1252_1_22869 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_19887 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19895 ι ec_h0 C c d) ec53842_1252_1_965) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_8166 ec53842_1252_1_9787) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21164 ι ec_h0 C c k d s B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_19887 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19895 ι ec_h0 C c d) ec53842_1252_1_965) ec53842_1252_1_8166 ec53842_1252_1_9787 (ec53842_1252_1_21165 ι ec_h0 C c k d s B (ec53842_1252_1_19887 ι ec_h0 C c d) ec53842_1252_1_8080 (nat_lit 65536) (ec53842_1252_1_21158 ι ec_h0 C c k d s B ec53842_1252_1_2991 (ec53842_1252_1_19887 ι ec_h0 C c d) (ec53842_1252_1_19987 ι ec_h0 C c k d s) (ec53842_1252_1_21932 ι ec_h0 C c k d s B))) (ec53842_1252_1_22445 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22873 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_8166 ec53842_1252_1_9787) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_22869 ι ec_h0 C c k d s B ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_19895 ι ec_h0 C c d)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 5))).1)

private theorem ec53842_1252_1_22875 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.mul (Nat.succ (nat_lit 5734799)) ec53842_1252_1_10713) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21167 ι ec_h0 C c k d s B ec53842_1252_1_10713 Bool.true (nat_lit 5734799) (ec53842_1252_1_22873 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_23076 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_10954 ec53842_1252_1_10341) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_22535 ι ec_h0 C c k d s B hB (ec53842_1252_1_21167 ι ec_h0 C c k d s B ec53842_1252_1_10308 Bool.false (nat_lit 17240334807334911999999) (ec53842_1252_1_21168 ι ec_h0 C c k d s B (ec53842_1252_1_11895 k) (ec53842_1252_1_11878 s) ec53842_1252_1_7841 ec53842_1252_1_8982 (ec53842_1252_1_21158 ι ec_h0 C c k d s B ec53842_1252_1_2482 (ec53842_1252_1_11895 k) (ec53842_1252_1_19919 ι ec_h0 C c d s) (ec53842_1252_1_21955 ι ec_h0 C c k d s B)) (ec53842_1252_1_21161 ι ec_h0 C c k d s B ec53842_1252_1_5711 (ec53842_1252_1_11878 s) (ec53842_1252_1_20833 ι ec_h0 C c k d s B) (ec53842_1252_1_21717 ι ec_h0 C c k d s B)) (ec53842_1252_1_20120_s841 ι ec_h0 C c S k genericMarker d s hs)))

private theorem ec53842_1252_1_23219 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_10057 ec53842_1252_1_10730) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_22278 ι ec_h0 C c k d s B hB (ec53842_1252_1_22875 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_23223 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) ec53842_1252_1_11319 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11222 ec53842_1252_1_11319) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21173 ι ec_h0 C c k d s B ec53842_1252_1_11222 ec53842_1252_1_11319 Bool.true Bool.false (ec53842_1252_1_23219 ι ec_h0 C c k d s B hB)

private theorem ec53842_1252_1_23399 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11222 ec53842_1252_1_11319) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_23223 ι ec_h0 C c k d s B hB (ec53842_1252_1_23076 ι ec_h0 C c S k genericMarker d s hs B hB)

private theorem ec53842_1252_1_23400_s841_oai :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) ec53842_1252_1_11612 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11535 ec53842_1252_1_11612) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21173 ι ec_h0 C c k d s B ec53842_1252_1_11535 ec53842_1252_1_11612 Bool.true Bool.true (ec53842_1252_1_23399 ι ec_h0 C c S k genericMarker d s hs B hB)

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23400_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23400_s841_oai
