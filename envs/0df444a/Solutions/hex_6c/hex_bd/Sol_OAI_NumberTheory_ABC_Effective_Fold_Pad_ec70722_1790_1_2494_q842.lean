-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2494_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:32:42.180033+00:00
-- url     : https://prove2.me/submissions/af4397fc-71f5-4507-b923-564ce13608c7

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
import Definitions.hex_c9.hex_5f.Def_OAIQ842AE003
import Definitions.hex_d6.hex_3d.Def_OAIQ842AE005
import Theorems.hex_d0.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_fd.hex_50.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_q842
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
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_4e.hex_eb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_ElementaryMove
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The folded elementary move

Our padding approach to §9 is described at `Fold.Encoding`. Here we
show that the foldable-ride requirement with that encoding permits elementary
moves (`Pad.canMove`).
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold.Pad
open ABC.Transport ABC.Decoder
open Hermite Real

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}
  {σ : ℝ} {m ν : ℕ}

private theorem ec70722_1642_1_266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1642_1_94 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)

private theorem ec70722_1642_1_267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)

private theorem ec70722_1642_1_268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)

private theorem ec70722_1642_1_269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_94 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)

private theorem ec70722_1642_1_271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec70722_1642_1_270 p σ m)

private theorem ec70722_1642_1_272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_1642_1_270 p σ m)

private theorem ec70722_1642_1_275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_1642_1_270 p σ m)

private theorem ec70722_1642_1_277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec70722_1642_1_270 p σ m)

private theorem ec70722_1642_1_279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_1642_1_270 p σ m)

private theorem ec70722_1642_1_280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) ec70722_1642_1_63 ec70722_1642_1_110 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec70722_1642_1_63) (Nat.mul n ec70722_1642_1_110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_279 p σ m ec70722_1642_1_63 ec70722_1642_1_110

private theorem ec70722_1642_1_286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_92 (ec70722_1642_1_263 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_92 (ec70722_1642_1_6 σ) (ec70722_1642_1_263 p σ m) (ec70722_1642_1_268 p σ m)

private theorem ec70722_1642_1_287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_91 (ec70722_1642_1_262 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_91 (ec70722_1642_1_31 p) (ec70722_1642_1_262 p σ m) (ec70722_1642_1_286 p σ m)

private theorem ec70722_1642_1_289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_90 (ec70722_1642_1_261 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_90 (ec70722_1642_1_15 p) (ec70722_1642_1_261 p σ m) (ec70722_1642_1_287 p σ m)

private theorem ec70722_1642_1_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_89 (ec70722_1642_1_260 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_89 (ec70722_1642_1_64 p) (ec70722_1642_1_260 p σ m) (ec70722_1642_1_289 p σ m)

private theorem ec70722_1642_1_294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1642_1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_94 ec70722_1642_1_88) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_269 p σ m ec70722_1642_1_88 ec70722_1642_1_9 (ec70722_1642_1_256 p σ m) (ec70722_1642_1_291 p σ m)

private theorem ec70722_1642_1_295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_88 (ec70722_1642_1_256 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_88 ec70722_1642_1_9 (ec70722_1642_1_256 p σ m) (ec70722_1642_1_291 p σ m)

private theorem ec70722_1642_1_298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_28 ec70722_1642_1_16) ec70722_1642_1_172 → @Eq Real ec70722_1642_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_28 ec70722_1642_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_157 ec70722_1642_1_172) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_271 p σ m ec70722_1642_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_28 ec70722_1642_1_16) ec70722_1642_1_157 ec70722_1642_1_172 (ec70722_1642_1_294 p σ m)

private theorem ec70722_1642_1_300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_86 (ec70722_1642_1_255 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_86 (ec70722_1642_1_73 p) (ec70722_1642_1_255 p σ m) (ec70722_1642_1_295 p σ m)

private theorem ec70722_1642_1_306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_82 (ec70722_1642_1_254 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_82 (ec70722_1642_1_57 σ) (ec70722_1642_1_254 p σ m) (ec70722_1642_1_300 p σ m)

private theorem ec70722_1642_1_311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_81 (ec70722_1642_1_253 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_81 (ec70722_1642_1_62 p) (ec70722_1642_1_253 p σ m) (ec70722_1642_1_306 p σ m)

private theorem ec70722_1642_1_316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_80 (ec70722_1642_1_251 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_80 (ec70722_1642_1_74 p) (ec70722_1642_1_251 p σ m) (ec70722_1642_1_311 p σ m)

private theorem ec70722_1642_1_323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_77 (ec70722_1642_1_248 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_77 (ec70722_1642_1_56 p) (ec70722_1642_1_248 p σ m) (ec70722_1642_1_316 p σ m)

private theorem ec70722_1642_1_334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_76 (ec70722_1642_1_246 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_76 (ec70722_1642_1_68 p) (ec70722_1642_1_246 p σ m) (ec70722_1642_1_323 p σ m)

private theorem ec70722_1642_1_341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_75 (ec70722_1642_1_243 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_75 (ec70722_1642_1_71 σ) (ec70722_1642_1_243 p σ m) (ec70722_1642_1_334 p σ m)

private theorem ec70722_1642_1_347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_72 (ec70722_1642_1_238 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_72 (ec70722_1642_1_96 p) (ec70722_1642_1_238 p σ m) (ec70722_1642_1_341 p σ m)

private theorem ec70722_1642_1_354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_66 (ec70722_1642_1_231 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_66 (ec70722_1642_1_145 p σ) (ec70722_1642_1_231 p m) (ec70722_1642_1_347 p σ m)

private theorem ec70722_1642_1_357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_54 (ec70722_1642_1_227 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_54 ec70722_1642_1_11 (ec70722_1642_1_227 p m) (ec70722_1642_1_354 p σ m)

private theorem ec70722_1642_1_359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) ec70722_1642_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1642_1_94 ec70722_1642_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_266 p σ m ec70722_1642_1_54 ec70722_1642_1_11 (ec70722_1642_1_227 p m) (ec70722_1642_1_354 p σ m)

private theorem ec70722_1642_1_362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_11) (Nat.mul (nat_lit 256) ec70722_1642_1_133) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_279 p σ m ec70722_1642_1_11 ec70722_1642_1_133 (nat_lit 256) (ec70722_1642_1_359 p σ m)

private theorem ec70722_1642_1_366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_49 (ec70722_1642_1_223 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_49 ec70722_1642_1_14 (ec70722_1642_1_223 p m) (ec70722_1642_1_357 p σ m)

private theorem ec70722_1642_1_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_47 (ec70722_1642_1_210 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_47 ec70722_1642_1_8 (ec70722_1642_1_210 p m) (ec70722_1642_1_366 p σ m)

private theorem ec70722_1642_1_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_45 (ec70722_1642_1_199 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_45 (ec70722_1642_1_24 m) (ec70722_1642_1_199 p) (ec70722_1642_1_368 p σ m)

private theorem ec70722_1642_1_375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_40 ec70722_1642_1_174 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_40 (ec70722_1642_1_85 p) ec70722_1642_1_174 (ec70722_1642_1_374 p σ m)

private theorem ec70722_1642_1_381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_36 ec70722_1642_1_123 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_36 ec70722_1642_1_87 ec70722_1642_1_123 (ec70722_1642_1_375 p σ m)

private theorem ec70722_1642_1_383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) ec70722_1642_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1642_1_94 ec70722_1642_1_30) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_266 p σ m ec70722_1642_1_30 ec70722_1642_1_63 ec70722_1642_1_79 (ec70722_1642_1_381 p σ m)

private theorem ec70722_1642_1_384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1642_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_94 ec70722_1642_1_30) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_269 p σ m ec70722_1642_1_30 ec70722_1642_1_63 ec70722_1642_1_79 (ec70722_1642_1_381 p σ m)

private theorem ec70722_1642_1_385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_30 ec70722_1642_1_79 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_30 ec70722_1642_1_63 ec70722_1642_1_79 (ec70722_1642_1_381 p σ m)

private theorem ec70722_1642_1_387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1642_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_94 ec70722_1642_1_19) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_269 p σ m ec70722_1642_1_19 ec70722_1642_1_16 ec70722_1642_1_58 (ec70722_1642_1_385 p σ m)

private theorem ec70722_1642_1_388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_19 ec70722_1642_1_58 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_19 ec70722_1642_1_16 ec70722_1642_1_58 (ec70722_1642_1_385 p σ m)

private theorem ec70722_1642_1_389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) ec70722_1642_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1642_1_94 ec70722_1642_1_19) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_266 p σ m ec70722_1642_1_19 ec70722_1642_1_16 ec70722_1642_1_58 (ec70722_1642_1_385 p σ m)

private theorem ec70722_1642_1_390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_1642_1_63)) (Nat.mul (nat_lit 594) ec70722_1642_1_112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_272 p σ m ec70722_1642_1_63 ec70722_1642_1_112 (nat_lit 594) (ec70722_1642_1_384 p σ m)

private theorem ec70722_1642_1_391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec70722_1642_1_63) (Nat.mul (nat_lit 406) ec70722_1642_1_110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_280 p σ m (nat_lit 406) (ec70722_1642_1_383 p σ m)

private theorem ec70722_1642_1_395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_5 ec70722_1642_1_35 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_5 ec70722_1642_1_25 ec70722_1642_1_35 (ec70722_1642_1_388 p σ m)

private theorem ec70722_1642_1_398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_16)) (Nat.mul (nat_lit 256) ec70722_1642_1_107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_272 p σ m ec70722_1642_1_16 ec70722_1642_1_107 (nat_lit 256) (ec70722_1642_1_387 p σ m)

private theorem ec70722_1642_1_399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_11) ec70722_1642_1_135 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_1642_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_117 ec70722_1642_1_135) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_275 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_1642_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_11) ec70722_1642_1_117 ec70722_1642_1_135 (ec70722_1642_1_390 p σ m)

private theorem ec70722_1642_1_402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) ec70722_1642_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1642_1_94 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_266 p σ m (nat_lit 1) ec70722_1642_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 543506214516)) (ec70722_1642_1_395 p σ m)

private theorem ec70722_1642_1_406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec70722_1642_1_63) ec70722_1642_1_120 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec70722_1642_1_63) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_111 ec70722_1642_1_120) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_275 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec70722_1642_1_63) ec70722_1642_1_111 ec70722_1642_1_120 (ec70722_1642_1_398 p σ m)

private theorem ec70722_1642_1_411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec70722_1642_1_13) (Nat.mul (nat_lit 2) ec70722_1642_1_98) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_279 p σ m ec70722_1642_1_13 ec70722_1642_1_98 (nat_lit 2) (ec70722_1642_1_402 p σ m)

private theorem ec70722_1642_1_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) ec70722_1642_1_16 ec70722_1642_1_108 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_28 ec70722_1642_1_16) (Nat.add ec70722_1642_1_101 ec70722_1642_1_108) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_277 p σ m ec70722_1642_1_28 ec70722_1642_1_16 ec70722_1642_1_101 ec70722_1642_1_108 (ec70722_1642_1_411 p σ m)

private theorem ec70722_1642_1_450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_1642_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_117 ec70722_1642_1_135) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_399 p σ m (ec70722_1642_1_362 p σ m)

private theorem ec70722_1642_1_451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_117 ec70722_1642_1_135) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_450 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec70722_1642_1_461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec70722_1642_1_63) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_111 ec70722_1642_1_120) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_406 p σ m (ec70722_1642_1_391 p σ m)

private theorem ec70722_1642_1_462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_111 ec70722_1642_1_120) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_461 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec70722_1642_1_467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_28 ec70722_1642_1_16) (Nat.add ec70722_1642_1_101 ec70722_1642_1_108) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_419 p σ m (ec70722_1642_1_389 p σ m)

private theorem ec70722_1642_1_473 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @Eq Real ec70722_1642_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_28 ec70722_1642_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_157 ec70722_1642_1_172) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_298 p σ m (ec70722_1642_1_467 p σ m)

private theorem ec70722_1642_1_474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_157 ec70722_1642_1_172) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_473 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 12) (nat_lit 2) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec70722_1790_1_49 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec70722_1790_1_116 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec70722_1790_1_63) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70722_1790_1_63 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70722_1790_1_63 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 44) ec70722_1790_1_63

private theorem ec70722_1790_1_120 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec70722_1790_1_63) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70722_1790_1_63 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70722_1790_1_63 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_63 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 44) ec70722_1790_1_63

private theorem ec70722_1790_1_135 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec70722_1790_1_63), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70722_1790_1_63 s ec70722_1790_1_63 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 44) ec70722_1790_1_63

private theorem ec70722_1790_1_137 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec70722_1790_1_63) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70722_1790_1_63 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70722_1790_1_63 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_63 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 44) ec70722_1790_1_63

private theorem ec70722_1790_1_270 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel))

private theorem ec70722_1790_1_273 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 12) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 12) (nat_lit 2) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel))

private theorem ec70722_1790_1_275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_1790_1_61)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_1790_1_61)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70722_1790_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_1790_1_61) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_1790_1_49 p ec70722_1790_1_61 ((by decide +kernel))).2

private theorem ec70722_1790_1_276 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec70722_1790_1_277 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec70722_1790_1_278 :
    ∀ (σ : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) σ ec70722_1790_1_74)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70722_1790_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false σ)) :=
  fun (σ : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false σ ec70722_1790_1_74 ((by decide +kernel))).2.2.1

private theorem ec70722_1790_1_315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_1790_1_61)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70722_1790_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_1790_1_275 p).2.1

private theorem ec70722_1790_1_342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_1790_1_68 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec70722_1790_1_68 p) ec70722_1790_1_74)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec70722_1790_1_68 p) ec70722_1790_1_74)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70722_1790_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_68 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_1790_1_68 p) → @LE.le Real Real.instLE (ec70722_1790_1_68 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec70722_1790_1_68 p) ec70722_1790_1_74) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec70722_1790_1_68 p) ec70722_1790_1_74 ((by decide +kernel))).2

private theorem ec70722_1790_1_345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec70722_1790_1_68 p) ec70722_1790_1_74)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70722_1790_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_68 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_1790_1_342 p).2.1

private theorem ec70722_1790_1_388 :
    ∀ (σ : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec70722_1790_1_360 σ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_360 σ))) :=
  fun (σ : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec70722_1790_1_360 σ)).1

private theorem ec70722_1790_1_424 :
    ∀ (m : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec70722_1790_1_374 (ec70722_1790_1_42 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1790_1_374 (ec70722_1790_1_42 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 ec70722_1790_1_374 (ec70722_1790_1_42 m)

private theorem ec70722_1790_1_460 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec70722_1790_1_362 (ec70722_1790_1_42 m)) (ec70722_1790_1_42 m) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec70722_1790_1_362 (ec70722_1790_1_42 m) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec70722_1790_1_466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec70722_1790_1_362 ec70722_1790_1_65) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec70722_1790_1_65) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec70722_1790_1_65) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec70722_1790_1_362 ec70722_1790_1_65 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec70722_1790_1_482 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec70722_1790_1_374) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec70722_1790_1_87)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec70722_1790_1_374 ec70722_1790_1_87 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))

private theorem ec70722_1790_1_597 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70722_1790_1_63 (ec70722_1790_1_569 m) ec70722_1790_1_63 (ec70722_1790_1_569 m) :=
  fun (m : Nat) ↦ ec70722_1790_1_135 (ec70722_1790_1_569 m)

private theorem ec70722_1790_1_601 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70722_1790_1_63 (ec70722_1790_1_569 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70722_1790_1_63 (ec70722_1790_1_569 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_63 d) :=
  fun (m : Nat) ↦ ec70722_1790_1_120 (ec70722_1790_1_569 m)

private theorem ec70722_1790_1_603 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70722_1790_1_63 (ec70722_1790_1_569 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70722_1790_1_63 (ec70722_1790_1_569 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_63 d) :=
  fun (m : Nat) ↦ ec70722_1790_1_137 (ec70722_1790_1_569 m)

private theorem ec70722_1790_1_657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec70722_1790_1_472 m) (ec70722_1790_1_455 p t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_1790_1_472 m) (ec70722_1790_1_455 p t ℓ)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec70722_1790_1_472 m) (ec70722_1790_1_455 p t ℓ)

private theorem ec70722_1790_1_689 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec70722_1790_1_470 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) (ec70722_1790_1_42 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec70722_1790_1_470 m) (ec70722_1790_1_42 m) Bool.false (nat_lit 10) (nat_lit 0) (ec70722_1790_1_460 m)

private theorem ec70722_1790_1_703 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70722_1790_1_512) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec70722_1790_1_512 Bool.false (nat_lit 10000000000) (nat_lit 1) ec70722_1790_1_466

private theorem ec70722_1790_1_1033 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70722_1790_1_63 (ec70722_1790_1_569 m) ec70722_1790_1_30 (ec70722_1790_1_499 m) :=
  fun (m : Nat) ↦ ec70722_1790_1_116 (ec70722_1790_1_569 m) ec70722_1790_1_30 (ec70722_1790_1_42 m) (ec70722_1790_1_499 m) (ec70722_1790_1_597 m)

private theorem ec70722_1790_1_1469 :
    ∀ (m : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_1790_1_470 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 44) ec70722_1790_1_63 (ec70722_1790_1_569 m) (Nat.add ec70722_1790_1_321 ec70722_1790_1_363) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_1790_1_470 m) (nat_lit 0) ec70722_1790_1_123 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec70722_1790_1_596 m)) (ec70722_1790_1_601 m (nat_lit 1) (ec70722_1790_1_470 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec70722_1790_1_1033 m)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_1790_1_596 m) ec70722_1790_1_321 ec70722_1790_1_363 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_1790_1_596 m) ec70722_1790_1_214 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_1790_1_596 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_1790_1_42 m) (nat_lit 0) ec70722_1790_1_189 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec70722_1790_1_596 m)) (ec70722_1790_1_603 m ec70722_1790_1_30 (ec70722_1790_1_42 m) (ec70722_1790_1_499 m) (ec70722_1790_1_597 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 m).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_1790_1_596 m) (ec70722_1790_1_89 m) (ec70722_1790_1_470 m) ec70722_1790_1_221 ec70722_1790_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_1790_1_596 m) (ec70722_1790_1_42 m) ec70722_1790_1_177 (nat_lit 10) (ec70722_1790_1_601 m ec70722_1790_1_30 (ec70722_1790_1_42 m) (ec70722_1790_1_499 m) (ec70722_1790_1_597 m))) (ec70722_1790_1_603 m (nat_lit 1) (ec70722_1790_1_470 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec70722_1790_1_1033 m)) (ec70722_1790_1_689 m)))

private theorem ec70722_1790_1_1552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_730 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)

private theorem ec70722_1790_1_1553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) d t_1 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)

private theorem ec70722_1790_1_1554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7931071955075392) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7931071955075392) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7931071955075392) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_730 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)

private theorem ec70722_1790_1_1555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)

private theorem ec70722_1790_1_1557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec70722_1790_1_1556 p σ m ν t ℓ)

private theorem ec70722_1790_1_1558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_1790_1_1556 p σ m ν t ℓ)

private theorem ec70722_1790_1_1559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_1790_1_1556 p σ m ν t ℓ)

private theorem ec70722_1790_1_1560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_1790_1_1556 p σ m ν t ℓ)

private theorem ec70722_1790_1_1561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_1790_1_1556 p σ m ν t ℓ)

private theorem ec70722_1790_1_1562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_1790_1_1556 p σ m ν t ℓ)

private theorem ec70722_1790_1_1564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec70722_1790_1_1556 p σ m ν t ℓ)

private theorem ec70722_1790_1_1565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_1790_1_1556 p σ m ν t ℓ)

private theorem ec70722_1790_1_1566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_1790_1_1556 p σ m ν t ℓ)

private theorem ec70722_1790_1_1567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (ec70722_1790_1_472 m) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_1790_1_472 m) y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1564 p σ m ν t ℓ (ec70722_1790_1_472 m)

private theorem ec70722_1790_1_1569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_87 ec70722_1790_1_743 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec70722_1790_1_87) (Nat.mul n ec70722_1790_1_743) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1565 p σ m ν t ℓ ec70722_1790_1_87 ec70722_1790_1_743

private theorem ec70722_1790_1_1570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_389 ec70722_1790_1_776 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec70722_1790_1_389) (Nat.mul n ec70722_1790_1_776) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1565 p σ m ν t ℓ ec70722_1790_1_389 ec70722_1790_1_776

private theorem ec70722_1790_1_1571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_40 ec70722_1790_1_1015 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec70722_1790_1_40) (Nat.mul n ec70722_1790_1_1015) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1565 p σ m ν t ℓ ec70722_1790_1_40 ec70722_1790_1_1015

private theorem ec70722_1790_1_1585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) ec70722_1790_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_730 ec70722_1790_1_707) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1554 p σ m ν t ℓ ec70722_1790_1_707 ec70722_1790_1_48 (ec70722_1790_1_1549 p σ m ν t ℓ) (ec70722_1790_1_1555 p σ m ν t ℓ)

private theorem ec70722_1790_1_1586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_707 (ec70722_1790_1_1549 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_707 ec70722_1790_1_48 (ec70722_1790_1_1549 p σ m ν t ℓ) (ec70722_1790_1_1555 p σ m ν t ℓ)

private theorem ec70722_1790_1_1598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1790_1_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_730 ec70722_1790_1_702) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1552 p σ m ν t ℓ ec70722_1790_1_702 ec70722_1790_1_41 (ec70722_1790_1_1547 p σ m ν t ℓ) (ec70722_1790_1_1586 p σ m ν t ℓ)

private theorem ec70722_1790_1_1599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_702 (ec70722_1790_1_1547 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_702 ec70722_1790_1_41 (ec70722_1790_1_1547 p σ m ν t ℓ) (ec70722_1790_1_1586 p σ m ν t ℓ)

private theorem ec70722_1790_1_1603 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1578 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1580 t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1578 ec70722_1790_1_1580) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1566 p σ m ν t ℓ ec70722_1790_1_1578 ec70722_1790_1_1580

private theorem ec70722_1790_1_1604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1578 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1580 t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1578 ec70722_1790_1_1580) (Bool.or Bool.true t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1603 p σ m ν t ℓ Bool.true

private theorem ec70722_1790_1_1605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1578 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1580 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1578 ec70722_1790_1_1580) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1604 p σ m ν t ℓ Bool.true

private theorem ec70722_1790_1_1622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_219 ec70722_1790_1_1269 → @Eq Real ec70722_1790_1_41 ec70722_1790_1_219 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1030 ec70722_1790_1_1269) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1557 p σ m ν t ℓ ec70722_1790_1_41 ec70722_1790_1_219 ec70722_1790_1_1030 ec70722_1790_1_1269 (ec70722_1790_1_1598 p σ m ν t ℓ)

private theorem ec70722_1790_1_1631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_688 (ec70722_1790_1_1544 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_688 (ec70722_1790_1_98 m) (ec70722_1790_1_1544 p σ m ν t ℓ) (ec70722_1790_1_1599 p σ m ν t ℓ)

private theorem ec70722_1790_1_1653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_677 (ec70722_1790_1_1535 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_677 ec70722_1790_1_39 (ec70722_1790_1_1535 p σ m ν t ℓ) (ec70722_1790_1_1631 p σ m ν t ℓ)

private theorem ec70722_1790_1_1654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) ec70722_1790_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_730 ec70722_1790_1_677) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1554 p σ m ν t ℓ ec70722_1790_1_677 ec70722_1790_1_39 (ec70722_1790_1_1535 p σ m ν t ℓ) (ec70722_1790_1_1631 p σ m ν t ℓ)

private theorem ec70722_1790_1_1655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1790_1_39) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_730 ec70722_1790_1_677) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1552 p σ m ν t ℓ ec70722_1790_1_677 ec70722_1790_1_39 (ec70722_1790_1_1535 p σ m ν t ℓ) (ec70722_1790_1_1631 p σ m ν t ℓ)

private theorem ec70722_1790_1_1666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1790_1_39)) (Nat.mul (nat_lit 256) ec70722_1790_1_1017) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1560 p σ m ν t ℓ ec70722_1790_1_39 ec70722_1790_1_1017 (nat_lit 256) (ec70722_1790_1_1655 p σ m ν t ℓ)

private theorem ec70722_1790_1_1685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_668 (ec70722_1790_1_1517 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_668 ec70722_1790_1_40 (ec70722_1790_1_1517 p σ m ν t ℓ) (ec70722_1790_1_1653 p σ m ν t ℓ)

private theorem ec70722_1790_1_1686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) ec70722_1790_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_730 ec70722_1790_1_668) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1554 p σ m ν t ℓ ec70722_1790_1_668 ec70722_1790_1_40 (ec70722_1790_1_1517 p σ m ν t ℓ) (ec70722_1790_1_1653 p σ m ν t ℓ)

private theorem ec70722_1790_1_1691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_409 ec70722_1790_1_785 → @LE.le Real Real.instLE ec70722_1790_1_79 ec70722_1790_1_409 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1027 ec70722_1790_1_785) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1559 p σ m ν t ℓ ec70722_1790_1_79 ec70722_1790_1_409 ec70722_1790_1_1027 ec70722_1790_1_785 (ec70722_1790_1_1666 p σ m ν t ℓ)

private theorem ec70722_1790_1_1701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec70722_1790_1_40) (Nat.mul (nat_lit 2) ec70722_1790_1_1015) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1571 p σ m ν t ℓ (nat_lit 2) (ec70722_1790_1_1686 p σ m ν t ℓ)

private theorem ec70722_1790_1_1702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70722_1790_1_40) (Nat.mul (nat_lit 1) ec70722_1790_1_1015) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1571 p σ m ν t ℓ (nat_lit 1) (ec70722_1790_1_1686 p σ m ν t ℓ)

private theorem ec70722_1790_1_1709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_666 (ec70722_1790_1_1499 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_666 (ec70722_1790_1_115 p) (ec70722_1790_1_1499 p σ m ν t ℓ) (ec70722_1790_1_1685 p σ m ν t ℓ)

private theorem ec70722_1790_1_1710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (ec70722_1790_1_115 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_730 ec70722_1790_1_666) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1554 p σ m ν t ℓ ec70722_1790_1_666 (ec70722_1790_1_115 p) (ec70722_1790_1_1499 p σ m ν t ℓ) (ec70722_1790_1_1685 p σ m ν t ℓ)

private theorem ec70722_1790_1_1717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_39 ec70722_1790_1_1020 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1790_1_105 ec70722_1790_1_39) (Nat.add ec70722_1790_1_1018 ec70722_1790_1_1020) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1564 p σ m ν t ℓ ec70722_1790_1_105 ec70722_1790_1_39 ec70722_1790_1_1018 ec70722_1790_1_1020 (ec70722_1790_1_1701 p σ m ν t ℓ)

private theorem ec70722_1790_1_1718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_48 ec70722_1790_1_1036 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1790_1_88 ec70722_1790_1_48) (Nat.add ec70722_1790_1_1021 ec70722_1790_1_1036) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1564 p σ m ν t ℓ ec70722_1790_1_88 ec70722_1790_1_48 ec70722_1790_1_1021 ec70722_1790_1_1036 (ec70722_1790_1_1702 p σ m ν t ℓ)

private theorem ec70722_1790_1_1725 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70722_1790_1_115 p)) (Nat.mul (nat_lit 2) ec70722_1790_1_1013) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1565 p σ m ν t ℓ (ec70722_1790_1_115 p) ec70722_1790_1_1013 (nat_lit 2) (ec70722_1790_1_1710 p σ m ν t ℓ)

private theorem ec70722_1790_1_1735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (ec70722_1790_1_472 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_730 ec70722_1790_1_655) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1554 p σ m ν t ℓ ec70722_1790_1_655 (ec70722_1790_1_472 m) (ec70722_1790_1_1492 p σ m ν t ℓ) (ec70722_1790_1_1709 p σ m ν t ℓ)

private theorem ec70722_1790_1_1736 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_1790_1_472 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_730 ec70722_1790_1_655) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1552 p σ m ν t ℓ ec70722_1790_1_655 (ec70722_1790_1_472 m) (ec70722_1790_1_1492 p σ m ν t ℓ) (ec70722_1790_1_1709 p σ m ν t ℓ)

private theorem ec70722_1790_1_1737 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_655 (ec70722_1790_1_1492 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_655 (ec70722_1790_1_472 m) (ec70722_1790_1_1492 p σ m ν t ℓ) (ec70722_1790_1_1709 p σ m ν t ℓ)

private theorem ec70722_1790_1_1747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (ec70722_1790_1_455 p t ℓ) ec70722_1790_1_823 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_1790_1_472 m) (ec70722_1790_1_455 p t ℓ)) (Nat.add ec70722_1790_1_1009 ec70722_1790_1_823) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1567 p σ m ν t ℓ (ec70722_1790_1_455 p t ℓ) ec70722_1790_1_1009 ec70722_1790_1_823 (ec70722_1790_1_1735 p σ m ν t ℓ)

private theorem ec70722_1790_1_1748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (ec70722_1790_1_423 m) ec70722_1790_1_1074 → @Eq Real (ec70722_1790_1_472 m) (ec70722_1790_1_423 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1010 ec70722_1790_1_1074) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1557 p σ m ν t ℓ (ec70722_1790_1_472 m) (ec70722_1790_1_423 m) ec70722_1790_1_1010 ec70722_1790_1_1074 (ec70722_1790_1_1736 p σ m ν t ℓ)

private theorem ec70722_1790_1_1754 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1790_1_88 ec70722_1790_1_48) (Nat.add ec70722_1790_1_1021 ec70722_1790_1_1036) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1718 p σ m ν t ℓ (ec70722_1790_1_1585 p σ m ν t ℓ)

private theorem ec70722_1790_1_1760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_628 (ec70722_1790_1_1489 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_628 (ec70722_1790_1_100 ν) (ec70722_1790_1_1489 p σ m ν t ℓ) (ec70722_1790_1_1737 p σ m ν t ℓ)

private theorem ec70722_1790_1_1779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_1790_1_489 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_730 ec70722_1790_1_619) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1552 p σ m ν t ℓ ec70722_1790_1_619 (ec70722_1790_1_489 m) (ec70722_1790_1_1480 p σ m ν t ℓ) (ec70722_1790_1_1760 p σ m ν t ℓ)

private theorem ec70722_1790_1_1780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_619 (ec70722_1790_1_1480 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_619 (ec70722_1790_1_489 m) (ec70722_1790_1_1480 p σ m ν t ℓ) (ec70722_1790_1_1760 p σ m ν t ℓ)

private theorem ec70722_1790_1_1795 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70722_1790_1_489 m))) (Nat.mul (nat_lit 65536) ec70722_1790_1_1001) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1560 p σ m ν t ℓ (ec70722_1790_1_489 m) ec70722_1790_1_1001 (nat_lit 65536) (ec70722_1790_1_1779 p σ m ν t ℓ)

private theorem ec70722_1790_1_1804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (ec70722_1790_1_470 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_730 ec70722_1790_1_609) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1554 p σ m ν t ℓ ec70722_1790_1_609 (ec70722_1790_1_470 m) (ec70722_1790_1_1476 p σ m ν t ℓ) (ec70722_1790_1_1780 p σ m ν t ℓ)

private theorem ec70722_1790_1_1805 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_1790_1_470 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_730 ec70722_1790_1_609) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1552 p σ m ν t ℓ ec70722_1790_1_609 (ec70722_1790_1_470 m) (ec70722_1790_1_1476 p σ m ν t ℓ) (ec70722_1790_1_1780 p σ m ν t ℓ)

private theorem ec70722_1790_1_1806 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_609 (ec70722_1790_1_1476 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_609 (ec70722_1790_1_470 m) (ec70722_1790_1_1476 p σ m ν t ℓ) (ec70722_1790_1_1780 p σ m ν t ℓ)

private theorem ec70722_1790_1_1811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_1790_1_470 m) ec70722_1790_1_155) ec70722_1790_1_1138 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70722_1790_1_489 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_1790_1_470 m) ec70722_1790_1_155) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1003 ec70722_1790_1_1138) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1558 p σ m ν t ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70722_1790_1_489 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_1790_1_470 m) ec70722_1790_1_155) ec70722_1790_1_1003 ec70722_1790_1_1138 (ec70722_1790_1_1795 p σ m ν t ℓ)

private theorem ec70722_1790_1_1812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_155 ec70722_1790_1_755 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_1790_1_470 m) ec70722_1790_1_155) (Nat.add ec70722_1790_1_988 ec70722_1790_1_755) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1564 p σ m ν t ℓ (ec70722_1790_1_470 m) ec70722_1790_1_155 ec70722_1790_1_988 ec70722_1790_1_755 (ec70722_1790_1_1804 p σ m ν t ℓ)

private theorem ec70722_1790_1_1813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (ec70722_1790_1_89 m) ec70722_1790_1_811 → @Eq Real (ec70722_1790_1_470 m) (ec70722_1790_1_89 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_987 ec70722_1790_1_811) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1557 p σ m ν t ℓ (ec70722_1790_1_470 m) (ec70722_1790_1_89 m) ec70722_1790_1_987 ec70722_1790_1_811 (ec70722_1790_1_1805 p σ m ν t ℓ)

private theorem ec70722_1790_1_1819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_599 (ec70722_1790_1_1473 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_599 (ec70722_1790_1_46 p) (ec70722_1790_1_1473 p σ m ν t ℓ) (ec70722_1790_1_1806 p σ m ν t ℓ)

private theorem ec70722_1790_1_1821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_1790_1_46 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_730 ec70722_1790_1_599) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1552 p σ m ν t ℓ ec70722_1790_1_599 (ec70722_1790_1_46 p) (ec70722_1790_1_1473 p σ m ν t ℓ) (ec70722_1790_1_1806 p σ m ν t ℓ)

private theorem ec70722_1790_1_1826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1790_1_105 ec70722_1790_1_39) (Nat.add ec70722_1790_1_1018 ec70722_1790_1_1020) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1717 p σ m ν t ℓ (ec70722_1790_1_1654 p σ m ν t ℓ)

private theorem ec70722_1790_1_1832 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real ec70722_1790_1_41 ec70722_1790_1_219 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1030 ec70722_1790_1_1269) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1622 p σ m ν t ℓ (ec70722_1790_1_1754 p σ m ν t ℓ)

private theorem ec70722_1790_1_1833 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1030 ec70722_1790_1_1269) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1832 p σ m ν t ℓ ec70722_1790_1_270

private theorem ec70722_1790_1_1834 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 570) (ec70722_1790_1_46 p))) (Nat.mul (nat_lit 570) ec70722_1790_1_984) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1560 p σ m ν t ℓ (ec70722_1790_1_46 p) ec70722_1790_1_984 (nat_lit 570) (ec70722_1790_1_1821 p σ m ν t ℓ)

private theorem ec70722_1790_1_1840 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_592 (ec70722_1790_1_1468 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_592 ec70722_1790_1_47 (ec70722_1790_1_1468 p σ m ν t ℓ) (ec70722_1790_1_1819 p σ m ν t ℓ)

private theorem ec70722_1790_1_1841 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1790_1_47) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_730 ec70722_1790_1_592) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1552 p σ m ν t ℓ ec70722_1790_1_592 ec70722_1790_1_47 (ec70722_1790_1_1468 p σ m ν t ℓ) (ec70722_1790_1_1819 p σ m ν t ℓ)

private theorem ec70722_1790_1_1847 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 21474836479)) ec70722_1790_1_1354) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1562 p σ m ν t ℓ ec70722_1790_1_1354 Bool.false (nat_lit 21474836479) (ec70722_1790_1_1833 p σ m ν t ℓ)

private theorem ec70722_1790_1_1848 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (ec70722_1790_1_400 p) ec70722_1790_1_896 → @Eq Real (ec70722_1790_1_400 p) (ec70722_1790_1_97 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_992 ec70722_1790_1_896) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1561 p σ m ν t ℓ (ec70722_1790_1_97 p) (ec70722_1790_1_400 p) ec70722_1790_1_992 ec70722_1790_1_896 (ec70722_1790_1_1834 p σ m ν t ℓ)

private theorem ec70722_1790_1_1853 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_243 ec70722_1790_1_1264 → @Eq Real ec70722_1790_1_47 ec70722_1790_1_243 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_972 ec70722_1790_1_1264) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1557 p σ m ν t ℓ ec70722_1790_1_47 ec70722_1790_1_243 ec70722_1790_1_972 ec70722_1790_1_1264 (ec70722_1790_1_1841 p σ m ν t ℓ)

private theorem ec70722_1790_1_1860 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_581 (ec70722_1790_1_1463 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_581 (ec70722_1790_1_425 p) (ec70722_1790_1_1463 p σ m ν t ℓ) (ec70722_1790_1_1840 p σ m ν t ℓ)

private theorem ec70722_1790_1_1861 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_1790_1_425 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_730 ec70722_1790_1_581) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1552 p σ m ν t ℓ ec70722_1790_1_581 (ec70722_1790_1_425 p) (ec70722_1790_1_1463 p σ m ν t ℓ) (ec70722_1790_1_1840 p σ m ν t ℓ)

private theorem ec70722_1790_1_1863 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1341 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1357 ec70722_1790_1_1341) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1566 p σ m ν t ℓ ec70722_1790_1_1357 ec70722_1790_1_1341 Bool.false Bool.false (ec70722_1790_1_1847 p σ m ν t ℓ)

private theorem ec70722_1790_1_1878 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (ec70722_1790_1_188 p) ec70722_1790_1_1016 → @Eq Real (ec70722_1790_1_425 p) (ec70722_1790_1_188 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_957 ec70722_1790_1_1016) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1557 p σ m ν t ℓ (ec70722_1790_1_425 p) (ec70722_1790_1_188 p) ec70722_1790_1_957 ec70722_1790_1_1016 (ec70722_1790_1_1861 p σ m ν t ℓ)

private theorem ec70722_1790_1_1882 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_1790_1_380 σ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_730 ec70722_1790_1_577) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1552 p σ m ν t ℓ ec70722_1790_1_577 (ec70722_1790_1_380 σ) (ec70722_1790_1_1458 p σ m ν t ℓ) (ec70722_1790_1_1860 p σ m ν t ℓ)

private theorem ec70722_1790_1_1883 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (ec70722_1790_1_380 σ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_730 ec70722_1790_1_577) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1554 p σ m ν t ℓ ec70722_1790_1_577 (ec70722_1790_1_380 σ) (ec70722_1790_1_1458 p σ m ν t ℓ) (ec70722_1790_1_1860 p σ m ν t ℓ)

private theorem ec70722_1790_1_1884 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_577 (ec70722_1790_1_1458 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_577 (ec70722_1790_1_380 σ) (ec70722_1790_1_1458 p σ m ν t ℓ) (ec70722_1790_1_1860 p σ m ν t ℓ)

private theorem ec70722_1790_1_1905 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_556 (ec70722_1790_1_1450 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_556 (ec70722_1790_1_692 p m t ℓ) (ec70722_1790_1_1450 p σ m ν t ℓ) (ec70722_1790_1_1884 p σ m ν t ℓ)

private theorem ec70722_1790_1_1918 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_541 (ec70722_1790_1_1444 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_541 (ec70722_1790_1_555 m ν) (ec70722_1790_1_1444 p σ m ν t ℓ) (ec70722_1790_1_1905 p σ m ν t ℓ)

private theorem ec70722_1790_1_1944 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_534 (ec70722_1790_1_1427 p σ m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_534 (ec70722_1790_1_938 p m ν t ℓ) (ec70722_1790_1_1427 p σ m t ℓ) (ec70722_1790_1_1918 p σ m ν t ℓ)

private theorem ec70722_1790_1_1962 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_524 (ec70722_1790_1_1419 p σ m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_524 (ec70722_1790_1_684 p m t ℓ) (ec70722_1790_1_1419 p σ m t ℓ) (ec70722_1790_1_1944 p σ m ν t ℓ)

private theorem ec70722_1790_1_1983 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_507 (ec70722_1790_1_1413 p σ m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_507 (ec70722_1790_1_676 p m t ℓ) (ec70722_1790_1_1413 p σ m t ℓ) (ec70722_1790_1_1962 p σ m ν t ℓ)

private theorem ec70722_1790_1_1984 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_1790_1_676 p m t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_730 ec70722_1790_1_507) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1552 p σ m ν t ℓ ec70722_1790_1_507 (ec70722_1790_1_676 p m t ℓ) (ec70722_1790_1_1413 p σ m t ℓ) (ec70722_1790_1_1962 p σ m ν t ℓ)

private theorem ec70722_1790_1_2001 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (ec70722_1790_1_661 p m t ℓ) ec70722_1790_1_1182 → @Eq Real (ec70722_1790_1_676 p m t ℓ) (ec70722_1790_1_661 p m t ℓ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_905 ec70722_1790_1_1182) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1557 p σ m ν t ℓ (ec70722_1790_1_676 p m t ℓ) (ec70722_1790_1_661 p m t ℓ) ec70722_1790_1_905 ec70722_1790_1_1182 (ec70722_1790_1_1984 p σ m ν t ℓ)

private theorem ec70722_1790_1_2002 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_494 (ec70722_1790_1_1405 p σ m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_494 (ec70722_1790_1_400 p) (ec70722_1790_1_1405 p σ m t ℓ) (ec70722_1790_1_1983 p σ m ν t ℓ)

private theorem ec70722_1790_1_2004 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (ec70722_1790_1_400 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_730 ec70722_1790_1_494) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1554 p σ m ν t ℓ ec70722_1790_1_494 (ec70722_1790_1_400 p) (ec70722_1790_1_1405 p σ m t ℓ) (ec70722_1790_1_1983 p σ m ν t ℓ)

private theorem ec70722_1790_1_2022 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_477 (ec70722_1790_1_1393 p σ m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_477 (ec70722_1790_1_491 p) (ec70722_1790_1_1393 p σ m t ℓ) (ec70722_1790_1_2002 p σ m ν t ℓ)

private theorem ec70722_1790_1_2049 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_459 (ec70722_1790_1_1382 p σ m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_459 (ec70722_1790_1_106 p) (ec70722_1790_1_1382 p σ m t ℓ) (ec70722_1790_1_2022 p σ m ν t ℓ)

private theorem ec70722_1790_1_2062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_450 (ec70722_1790_1_1376 p σ m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_450 (ec70722_1790_1_27 σ) (ec70722_1790_1_1376 p σ m t ℓ) (ec70722_1790_1_2049 p σ m ν t ℓ)

private theorem ec70722_1790_1_2063 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_1790_1_27 σ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_730 ec70722_1790_1_450) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1552 p σ m ν t ℓ ec70722_1790_1_450 (ec70722_1790_1_27 σ) (ec70722_1790_1_1376 p σ m t ℓ) (ec70722_1790_1_2049 p σ m ν t ℓ)

private theorem ec70722_1790_1_2080 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec70722_1790_1_425 p) (ec70722_1790_1_188 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_957 ec70722_1790_1_1016) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1878 p σ m ν t ℓ (ec70722_1790_1_1725 p σ m ν t ℓ)

private theorem ec70722_1790_1_2081 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_957 ec70722_1790_1_1016) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2080 p σ m ν t ℓ (ec70722_1790_1_345 p)

private theorem ec70722_1790_1_2093 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70722_1790_1_27 σ))) (Nat.mul (nat_lit 2) ec70722_1790_1_877) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1560 p σ m ν t ℓ (ec70722_1790_1_27 σ) ec70722_1790_1_877 (nat_lit 2) (ec70722_1790_1_2063 p σ m ν t ℓ)

private theorem ec70722_1790_1_2097 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_442 (ec70722_1790_1_1371 p σ m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_442 (ec70722_1790_1_326 p σ) (ec70722_1790_1_1371 p σ m t ℓ) (ec70722_1790_1_2062 p σ m ν t ℓ)

private theorem ec70722_1790_1_2103 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 21474836479)) ec70722_1790_1_1245) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1562 p σ m ν t ℓ ec70722_1790_1_1245 Bool.false (nat_lit 21474836479) (ec70722_1790_1_2081 p σ m ν t ℓ)

private theorem ec70722_1790_1_2109 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (ec70722_1790_1_380 σ) ec70722_1790_1_954 → @Eq Real (ec70722_1790_1_380 σ) (ec70722_1790_1_60 σ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_881 ec70722_1790_1_954) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1561 p σ m ν t ℓ (ec70722_1790_1_60 σ) (ec70722_1790_1_380 σ) ec70722_1790_1_881 ec70722_1790_1_954 (ec70722_1790_1_2093 p σ m ν t ℓ)

private theorem ec70722_1790_1_2112 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_1790_1_420 σ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_730 ec70722_1790_1_418) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1552 p σ m ν t ℓ ec70722_1790_1_418 (ec70722_1790_1_420 σ) (ec70722_1790_1_1353 p σ m t ℓ) (ec70722_1790_1_2097 p σ m ν t ℓ)

private theorem ec70722_1790_1_2113 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_418 (ec70722_1790_1_1353 p σ m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_418 (ec70722_1790_1_420 σ) (ec70722_1790_1_1353 p σ m t ℓ) (ec70722_1790_1_2097 p σ m ν t ℓ)

private theorem ec70722_1790_1_2120 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (ec70722_1790_1_390 σ) ec70722_1790_1_952 → @Eq Real (ec70722_1790_1_420 σ) (ec70722_1790_1_390 σ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_860 ec70722_1790_1_952) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1557 p σ m ν t ℓ (ec70722_1790_1_420 σ) (ec70722_1790_1_390 σ) ec70722_1790_1_860 ec70722_1790_1_952 (ec70722_1790_1_2112 p σ m ν t ℓ)

private theorem ec70722_1790_1_2123 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_399 (ec70722_1790_1_1316 p σ m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_399 (ec70722_1790_1_594 p) (ec70722_1790_1_1316 p σ m t ℓ) (ec70722_1790_1_2113 p σ m ν t ℓ)

private theorem ec70722_1790_1_2134 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_361 (ec70722_1790_1_1244 p m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_361 (ec70722_1790_1_765 p σ) (ec70722_1790_1_1244 p m t ℓ) (ec70722_1790_1_2123 p σ m ν t ℓ)

private theorem ec70722_1790_1_2144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_347 (ec70722_1790_1_1216 p m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_347 ec70722_1790_1_44 (ec70722_1790_1_1216 p m t ℓ) (ec70722_1790_1_2134 p σ m ν t ℓ)

private theorem ec70722_1790_1_2155 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (ec70722_1790_1_455 p t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_730 ec70722_1790_1_327) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1554 p σ m ν t ℓ ec70722_1790_1_327 (ec70722_1790_1_455 p t ℓ) (ec70722_1790_1_1098 m) (ec70722_1790_1_2144 p σ m ν t ℓ)

private theorem ec70722_1790_1_2157 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_327 (ec70722_1790_1_1098 m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_327 (ec70722_1790_1_455 p t ℓ) (ec70722_1790_1_1098 m) (ec70722_1790_1_2144 p σ m ν t ℓ)

private theorem ec70722_1790_1_2160 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real ec70722_1790_1_47 ec70722_1790_1_243 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_972 ec70722_1790_1_1264) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1853 p σ m ν t ℓ (ec70722_1790_1_1826 p σ m ν t ℓ)

private theorem ec70722_1790_1_2162 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_972 ec70722_1790_1_1264) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2160 p σ m ν t ℓ ec70722_1790_1_273

private theorem ec70722_1790_1_2167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_307 (ec70722_1790_1_1084 m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_307 ec70722_1790_1_45 (ec70722_1790_1_1084 m) (ec70722_1790_1_2157 p σ m ν t ℓ)

private theorem ec70722_1790_1_2169 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1790_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_730 ec70722_1790_1_307) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1552 p σ m ν t ℓ ec70722_1790_1_307 ec70722_1790_1_45 (ec70722_1790_1_1084 m) (ec70722_1790_1_2157 p σ m ν t ℓ)

private theorem ec70722_1790_1_2171 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 21474836479)) ec70722_1790_1_1340) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1562 p σ m ν t ℓ ec70722_1790_1_1340 Bool.false (nat_lit 21474836479) (ec70722_1790_1_2162 p σ m ν t ℓ)

private theorem ec70722_1790_1_2178 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (ec70722_1790_1_42 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_730 ec70722_1790_1_238) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1554 p σ m ν t ℓ ec70722_1790_1_238 (ec70722_1790_1_42 m) (ec70722_1790_1_1060 m) (ec70722_1790_1_2167 p σ m ν t ℓ)

private theorem ec70722_1790_1_2179 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_238 (ec70722_1790_1_1060 m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_238 (ec70722_1790_1_42 m) (ec70722_1790_1_1060 m) (ec70722_1790_1_2167 p σ m ν t ℓ)

private theorem ec70722_1790_1_2180 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_527 ec70722_1790_1_791 → @Eq Real ec70722_1790_1_527 ec70722_1790_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_816 ec70722_1790_1_791) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1561 p σ m ν t ℓ ec70722_1790_1_45 ec70722_1790_1_527 ec70722_1790_1_816 ec70722_1790_1_791 (ec70722_1790_1_2169 p σ m ν t ℓ)

private theorem ec70722_1790_1_2193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec70722_1790_1_42 m)) (Nat.mul (nat_lit 10) ec70722_1790_1_809) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1565 p σ m ν t ℓ (ec70722_1790_1_42 m) ec70722_1790_1_809 (nat_lit 10) (ec70722_1790_1_2178 p σ m ν t ℓ)

private theorem ec70722_1790_1_2196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_181 ec70722_1790_1_907 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_181 (ec70722_1790_1_490 m) ec70722_1790_1_907 (ec70722_1790_1_2179 p σ m ν t ℓ)

private theorem ec70722_1790_1_2206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_134 ec70722_1790_1_671 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_134 ec70722_1790_1_527 ec70722_1790_1_671 (ec70722_1790_1_2196 p σ m ν t ℓ)

private theorem ec70722_1790_1_2207 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) ec70722_1790_1_527 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_730 ec70722_1790_1_134) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1554 p σ m ν t ℓ ec70722_1790_1_134 ec70722_1790_1_527 ec70722_1790_1_671 (ec70722_1790_1_2196 p σ m ν t ℓ)

private theorem ec70722_1790_1_2219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1790_1_389) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_730 ec70722_1790_1_51) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1552 p σ m ν t ℓ ec70722_1790_1_51 ec70722_1790_1_389 ec70722_1790_1_503 (ec70722_1790_1_2206 p σ m ν t ℓ)

private theorem ec70722_1790_1_2220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_51 ec70722_1790_1_503 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_51 ec70722_1790_1_389 ec70722_1790_1_503 (ec70722_1790_1_2206 p σ m ν t ℓ)

private theorem ec70722_1790_1_2221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) ec70722_1790_1_389 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_730 ec70722_1790_1_51) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1554 p σ m ν t ℓ ec70722_1790_1_51 ec70722_1790_1_389 ec70722_1790_1_503 (ec70722_1790_1_2206 p σ m ν t ℓ)

private theorem ec70722_1790_1_2228 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_31 ec70722_1790_1_217 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_31 ec70722_1790_1_374 ec70722_1790_1_217 (ec70722_1790_1_2220 p σ m ν t ℓ)

private theorem ec70722_1790_1_2229 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1790_1_374) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_730 ec70722_1790_1_31) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1552 p σ m ν t ℓ ec70722_1790_1_31 ec70722_1790_1_374 ec70722_1790_1_217 (ec70722_1790_1_2220 p σ m ν t ℓ)

private theorem ec70722_1790_1_2230 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) ec70722_1790_1_374 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_730 ec70722_1790_1_31) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1554 p σ m ν t ℓ ec70722_1790_1_31 ec70722_1790_1_374 ec70722_1790_1_217 (ec70722_1790_1_2220 p σ m ν t ℓ)

private theorem ec70722_1790_1_2231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_1790_1_389)) (Nat.mul (nat_lit 594) ec70722_1790_1_774) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1560 p σ m ν t ℓ ec70722_1790_1_389 ec70722_1790_1_774 (nat_lit 594) (ec70722_1790_1_2219 p σ m ν t ℓ)

private theorem ec70722_1790_1_2233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec70722_1790_1_389) (Nat.mul (nat_lit 100) ec70722_1790_1_776) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1570 p σ m ν t ℓ (nat_lit 100) (ec70722_1790_1_2221 p σ m ν t ℓ)

private theorem ec70722_1790_1_2234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec70722_1790_1_389) (Nat.mul (nat_lit 406) ec70722_1790_1_776) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1570 p σ m ν t ℓ (nat_lit 406) (ec70722_1790_1_2221 p σ m ν t ℓ)

private theorem ec70722_1790_1_2239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_40 ec70722_1790_1_1015 → @Eq Real ec70722_1790_1_40 ec70722_1790_1_389 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_774 ec70722_1790_1_1015) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1561 p σ m ν t ℓ ec70722_1790_1_389 ec70722_1790_1_40 ec70722_1790_1_774 ec70722_1790_1_1015 (ec70722_1790_1_2219 p σ m ν t ℓ)

private theorem ec70722_1790_1_2243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) ec70722_1790_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_730 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1554 p σ m ν t ℓ (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7931071955075392)) (ec70722_1790_1_2228 p σ m ν t ℓ)

private theorem ec70722_1790_1_2244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1790_1_87) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_730 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1552 p σ m ν t ℓ (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7931071955075392)) (ec70722_1790_1_2228 p σ m ν t ℓ)

private theorem ec70722_1790_1_2245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_152 ec70722_1790_1_751 → @Eq Real ec70722_1790_1_374 ec70722_1790_1_152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_754 ec70722_1790_1_751) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1557 p σ m ν t ℓ ec70722_1790_1_374 ec70722_1790_1_152 ec70722_1790_1_754 ec70722_1790_1_751 (ec70722_1790_1_2229 p σ m ν t ℓ)

private theorem ec70722_1790_1_2246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (ec70722_1790_1_42 m) ec70722_1790_1_809 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1790_1_374 (ec70722_1790_1_42 m)) (Nat.add ec70722_1790_1_750 ec70722_1790_1_809) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1564 p σ m ν t ℓ ec70722_1790_1_374 (ec70722_1790_1_42 m) ec70722_1790_1_750 ec70722_1790_1_809 (ec70722_1790_1_2230 p σ m ν t ℓ)

private theorem ec70722_1790_1_2247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_86 ec70722_1790_1_1039 → @LE.le Real Real.instLE ec70722_1790_1_415 ec70722_1790_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_790 ec70722_1790_1_1039) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1559 p σ m ν t ℓ ec70722_1790_1_415 ec70722_1790_1_86 ec70722_1790_1_790 ec70722_1790_1_1039 (ec70722_1790_1_2231 p σ m ν t ℓ)

private theorem ec70722_1790_1_2249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec70722_1790_1_87)) (Nat.mul (nat_lit 69) ec70722_1790_1_744) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1560 p σ m ν t ℓ ec70722_1790_1_87 ec70722_1790_1_744 (nat_lit 69) (ec70722_1790_1_2244 p σ m ν t ℓ)

private theorem ec70722_1790_1_2250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec70722_1790_1_87) (Nat.mul (nat_lit 2) ec70722_1790_1_743) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1569 p σ m ν t ℓ (nat_lit 2) (ec70722_1790_1_2243 p σ m ν t ℓ)

private theorem ec70722_1790_1_2251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec70722_1790_1_87) (Nat.mul (nat_lit 1048576) ec70722_1790_1_743) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1569 p σ m ν t ℓ (nat_lit 1048576) (ec70722_1790_1_2243 p σ m ν t ℓ)

private theorem ec70722_1790_1_2253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_1790_1_87 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add (nat_lit 0) ec70722_1790_1_743) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1558 p σ m ν t ℓ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_1790_1_87 (nat_lit 0) ec70722_1790_1_743 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec70722_1790_1_1556 p σ m ν t ℓ)) (ec70722_1790_1_2243 p σ m ν t ℓ)

private theorem ec70722_1790_1_2254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add (nat_lit 0) ec70722_1790_1_743) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2253 p σ m ν t ℓ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec70722_1790_1_2255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_408 ec70722_1790_1_792 → @LT.lt Real Real.instLT ec70722_1790_1_139 ec70722_1790_1_408 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_762 ec70722_1790_1_792) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1558 p σ m ν t ℓ ec70722_1790_1_139 ec70722_1790_1_408 ec70722_1790_1_762 ec70722_1790_1_792 (ec70722_1790_1_2249 p σ m ν t ℓ)

private theorem ec70722_1790_1_2258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 558753591820247)) ec70722_1790_1_753) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1562 p σ m ν t ℓ ec70722_1790_1_753 Bool.true (nat_lit 558753591820247) (ec70722_1790_1_2254 p σ m ν t ℓ)

private theorem ec70722_1790_1_2261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real Real.instLE ec70722_1790_1_415 ec70722_1790_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_790 ec70722_1790_1_1039) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2247 p σ m ν t ℓ (ec70722_1790_1_1565 p σ m ν t ℓ ec70722_1790_1_48 ec70722_1790_1_1036 (nat_lit 256) (ec70722_1790_1_1585 p σ m ν t ℓ))

private theorem ec70722_1790_1_2262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_790 ec70722_1790_1_1039) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2261 p σ m ν t ℓ ec70722_1790_1_277

private theorem ec70722_1790_1_2266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec70722_1790_1_400 p) (ec70722_1790_1_97 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_992 ec70722_1790_1_896) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1848 p σ m ν t ℓ (ec70722_1790_1_2004 p σ m ν t ℓ)

private theorem ec70722_1790_1_2267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_992 ec70722_1790_1_896) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2266 p σ m ν t ℓ (ec70722_1790_1_315 p)

private theorem ec70722_1790_1_2268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 954539704319)) ec70722_1790_1_1191) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1562 p σ m ν t ℓ ec70722_1790_1_1191 Bool.false (nat_lit 954539704319) (ec70722_1790_1_2262 p σ m ν t ℓ)

private theorem ec70722_1790_1_2274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 42949672959)) ec70722_1790_1_1217) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1562 p σ m ν t ℓ ec70722_1790_1_1217 Bool.false (nat_lit 42949672959) (ec70722_1790_1_2267 p σ m ν t ℓ)

private theorem ec70722_1790_1_2277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1085 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1207 ec70722_1790_1_1085) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1566 p σ m ν t ℓ ec70722_1790_1_1207 ec70722_1790_1_1085 Bool.false Bool.false (ec70722_1790_1_2268 p σ m ν t ℓ)

private theorem ec70722_1790_1_2281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_1790_1_472 m) (ec70722_1790_1_455 p t ℓ)) (Nat.add ec70722_1790_1_1009 ec70722_1790_1_823) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1747 p σ m ν t ℓ (ec70722_1790_1_2155 p σ m ν t ℓ)

private theorem ec70722_1790_1_2282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real ec70722_1790_1_40 ec70722_1790_1_389 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_774 ec70722_1790_1_1015) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2239 p σ m ν t ℓ (ec70722_1790_1_1686 p σ m ν t ℓ)

private theorem ec70722_1790_1_2283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_774 ec70722_1790_1_1015) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2282 p σ m ν t ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec70722_1790_1_2284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real Real.instLE ec70722_1790_1_79 ec70722_1790_1_409 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1027 ec70722_1790_1_785) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1691 p σ m ν t ℓ (ec70722_1790_1_2234 p σ m ν t ℓ)

private theorem ec70722_1790_1_2285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1027 ec70722_1790_1_785) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2284 p σ m ν t ℓ ec70722_1790_1_276

private theorem ec70722_1790_1_2288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 244319214632959)) ec70722_1790_1_1166) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1562 p σ m ν t ℓ ec70722_1790_1_1166 Bool.false (nat_lit 244319214632959) (ec70722_1790_1_2283 p σ m ν t ℓ)

private theorem ec70722_1790_1_2289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 83886079)) ec70722_1790_1_1184) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1562 p σ m ν t ℓ ec70722_1790_1_1184 Bool.false (nat_lit 83886079) (ec70722_1790_1_2285 p σ m ν t ℓ)

private theorem ec70722_1790_1_2292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1186 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1175 ec70722_1790_1_1186) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1566 p σ m ν t ℓ ec70722_1790_1_1175 ec70722_1790_1_1186 Bool.false Bool.false (ec70722_1790_1_2288 p σ m ν t ℓ)

private theorem ec70722_1790_1_2298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec70722_1790_1_380 σ) (ec70722_1790_1_60 σ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_881 ec70722_1790_1_954) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2109 p σ m ν t ℓ (ec70722_1790_1_1883 p σ m ν t ℓ)

private theorem ec70722_1790_1_2299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_881 ec70722_1790_1_954) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2298 p σ m ν t ℓ (ec70722_1790_1_278 σ)

private theorem ec70722_1790_1_2303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 21474836479)) ec70722_1790_1_1183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1562 p σ m ν t ℓ ec70722_1790_1_1183 Bool.false (nat_lit 21474836479) (ec70722_1790_1_2299 p σ m ν t ℓ)

private theorem ec70722_1790_1_2304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec70722_1790_1_420 σ) (ec70722_1790_1_390 σ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_860 ec70722_1790_1_952) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2120 p σ m ν t ℓ (ec70722_1790_1_1882 p σ m ν t ℓ)

private theorem ec70722_1790_1_2305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_860 ec70722_1790_1_952) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2304 p σ m ν t ℓ (ec70722_1790_1_388 σ)

private theorem ec70722_1790_1_2310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1342 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1187 ec70722_1790_1_1342) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1566 p σ m ν t ℓ ec70722_1790_1_1187 ec70722_1790_1_1342 Bool.false Bool.false (ec70722_1790_1_2303 p σ m ν t ℓ)

private theorem ec70722_1790_1_2312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 21474836479)) ec70722_1790_1_1164) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1562 p σ m ν t ℓ ec70722_1790_1_1164 Bool.false (nat_lit 21474836479) (ec70722_1790_1_2305 p σ m ν t ℓ)

private theorem ec70722_1790_1_2314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec70722_1790_1_470 m) (ec70722_1790_1_89 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_987 ec70722_1790_1_811) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1813 p σ m ν t ℓ (ec70722_1790_1_2193 p σ m ν t ℓ)

private theorem ec70722_1790_1_2316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_987 ec70722_1790_1_811) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2314 p σ m ν t ℓ (ec70722_1790_1_689 m)

private theorem ec70722_1790_1_2323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1225 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1171 ec70722_1790_1_1225) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1566 p σ m ν t ℓ ec70722_1790_1_1171 ec70722_1790_1_1225 Bool.false Bool.false (ec70722_1790_1_2312 p σ m ν t ℓ)

private theorem ec70722_1790_1_2324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 327679)) ec70722_1790_1_1162) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1562 p σ m ν t ℓ ec70722_1790_1_1162 Bool.false (nat_lit 327679) (ec70722_1790_1_2316 p σ m ν t ℓ)

private theorem ec70722_1790_1_2329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1283 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1167 ec70722_1790_1_1283) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1566 p σ m ν t ℓ ec70722_1790_1_1167 ec70722_1790_1_1283 Bool.false Bool.false (ec70722_1790_1_2324 p σ m ν t ℓ)

private theorem ec70722_1790_1_2338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_1790_1_470 m) ec70722_1790_1_155) (Nat.add ec70722_1790_1_988 ec70722_1790_1_755) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1812 p σ m ν t ℓ (ec70722_1790_1_2251 p σ m ν t ℓ)

private theorem ec70722_1790_1_2385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70722_1790_1_489 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_1790_1_470 m) ec70722_1790_1_155) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1003 ec70722_1790_1_1138) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1811 p σ m ν t ℓ (ec70722_1790_1_2338 p σ m ν t ℓ)

private theorem ec70722_1790_1_2387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1003 ec70722_1790_1_1138) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2385 p σ m ν t ℓ ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec70722_1790_1_470 m)).2.1 (ec70722_1790_1_1469 m))

private theorem ec70722_1790_1_2388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec70722_1790_1_676 p m t ℓ) (ec70722_1790_1_661 p m t ℓ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_905 ec70722_1790_1_1182) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2001 p σ m ν t ℓ (ec70722_1790_1_2281 p σ m ν t ℓ)

private theorem ec70722_1790_1_2389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_905 ec70722_1790_1_1182) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2388 p σ m ν t ℓ (ec70722_1790_1_657 p m t ℓ)

private theorem ec70722_1790_1_2390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 327679)) ec70722_1790_1_1308) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1562 p σ m ν t ℓ ec70722_1790_1_1308 Bool.true (nat_lit 327679) (ec70722_1790_1_2387 p σ m ν t ℓ)

private theorem ec70722_1790_1_2391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 3276809)) ec70722_1790_1_1304) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1562 p σ m ν t ℓ ec70722_1790_1_1304 Bool.false (nat_lit 3276809) (ec70722_1790_1_2389 p σ m ν t ℓ)

private theorem ec70722_1790_1_2393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real ec70722_1790_1_527 ec70722_1790_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_816 ec70722_1790_1_791) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2180 p σ m ν t ℓ (ec70722_1790_1_2207 p σ m ν t ℓ)

private theorem ec70722_1790_1_2394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_816 ec70722_1790_1_791) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2393 p σ m ν t ℓ ec70722_1790_1_703

private theorem ec70722_1790_1_2395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_780 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1310 ec70722_1790_1_780) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1566 p σ m ν t ℓ ec70722_1790_1_1310 ec70722_1790_1_780 Bool.true Bool.true (ec70722_1790_1_2390 p σ m ν t ℓ)

private theorem ec70722_1790_1_2396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1248 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1306 ec70722_1790_1_1248) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1566 p σ m ν t ℓ ec70722_1790_1_1306 ec70722_1790_1_1248 Bool.false Bool.false (ec70722_1790_1_2391 p σ m ν t ℓ)

private theorem ec70722_1790_1_2399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 24438363914239)) ec70722_1790_1_1083) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1562 p σ m ν t ℓ ec70722_1790_1_1083 Bool.false (nat_lit 24438363914239) (ec70722_1790_1_2394 p σ m ν t ℓ)

private theorem ec70722_1790_1_2404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1790_1_374 (ec70722_1790_1_42 m)) (Nat.add ec70722_1790_1_750 ec70722_1790_1_809) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2246 p σ m ν t ℓ (ec70722_1790_1_2178 p σ m ν t ℓ)

private theorem ec70722_1790_1_2410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real ec70722_1790_1_374 ec70722_1790_1_152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_754 ec70722_1790_1_751) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2245 p σ m ν t ℓ (ec70722_1790_1_2250 p σ m ν t ℓ)

private theorem ec70722_1790_1_2411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_754 ec70722_1790_1_751) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2410 p σ m ν t ℓ ec70722_1790_1_482

private theorem ec70722_1790_1_2412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LT.lt Real Real.instLT ec70722_1790_1_139 ec70722_1790_1_408 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_762 ec70722_1790_1_792) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2255 p σ m ν t ℓ (ec70722_1790_1_2233 p σ m ν t ℓ)

private theorem ec70722_1790_1_2413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_762 ec70722_1790_1_792) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2412 p σ m ν t ℓ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec70722_1790_1_2415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 3276819)) ec70722_1790_1_1062) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1562 p σ m ν t ℓ ec70722_1790_1_1062 Bool.false (nat_lit 3276819) (ec70722_1790_1_2411 p σ m ν t ℓ)

private theorem ec70722_1790_1_2416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 8112817405951)) ec70722_1790_1_1064) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1562 p σ m ν t ℓ ec70722_1790_1_1064 Bool.true (nat_lit 8112817405951) (ec70722_1790_1_2413 p σ m ν t ℓ)

private theorem ec70722_1790_1_2417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1063 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1073 ec70722_1790_1_1063) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1566 p σ m ν t ℓ ec70722_1790_1_1073 ec70722_1790_1_1063 Bool.true Bool.false (ec70722_1790_1_2416 p σ m ν t ℓ)

private theorem ec70722_1790_1_2423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1187 ec70722_1790_1_1342) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2310 p σ m ν t ℓ (ec70722_1790_1_2171 p σ m ν t ℓ)

private theorem ec70722_1790_1_2424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec70722_1790_1_472 m) (ec70722_1790_1_423 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1010 ec70722_1790_1_1074) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1748 p σ m ν t ℓ (ec70722_1790_1_2404 p σ m ν t ℓ)

private theorem ec70722_1790_1_2425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1010 ec70722_1790_1_1074) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2424 p σ m ν t ℓ (ec70722_1790_1_424 m)

private theorem ec70722_1790_1_2427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 3276819)) ec70722_1790_1_1279) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1562 p σ m ν t ℓ ec70722_1790_1_1279 Bool.false (nat_lit 3276819) (ec70722_1790_1_2425 p σ m ν t ℓ)

private theorem ec70722_1790_1_2428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1377 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1401 ec70722_1790_1_1377) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1566 p σ m ν t ℓ ec70722_1790_1_1401 ec70722_1790_1_1377 Bool.false Bool.false (ec70722_1790_1_2423 p σ m ν t ℓ)

private theorem ec70722_1790_1_2437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1175 ec70722_1790_1_1186) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2292 p σ m ν t ℓ (ec70722_1790_1_2289 p σ m ν t ℓ)

private theorem ec70722_1790_1_2438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1171 ec70722_1790_1_1225) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2323 p σ m ν t ℓ (ec70722_1790_1_2274 p σ m ν t ℓ)

private theorem ec70722_1790_1_2439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1420 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1363 ec70722_1790_1_1420) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1566 p σ m ν t ℓ ec70722_1790_1_1363 ec70722_1790_1_1420 Bool.false Bool.false (ec70722_1790_1_2437 p σ m ν t ℓ)

private theorem ec70722_1790_1_2440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1395 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1369 ec70722_1790_1_1395) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1566 p σ m ν t ℓ ec70722_1790_1_1369 ec70722_1790_1_1395 Bool.false Bool.false (ec70722_1790_1_2438 p σ m ν t ℓ)

private theorem ec70722_1790_1_2442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1306 ec70722_1790_1_1248) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2396 p σ m ν t ℓ (ec70722_1790_1_2103 p σ m ν t ℓ)

private theorem ec70722_1790_1_2445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1310 ec70722_1790_1_780) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2395 p σ m ν t ℓ (ec70722_1790_1_2258 p σ m ν t ℓ)

private theorem ec70722_1790_1_2446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1298 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1350 ec70722_1790_1_1298) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1566 p σ m ν t ℓ ec70722_1790_1_1350 ec70722_1790_1_1298 Bool.true Bool.true (ec70722_1790_1_2445 p σ m ν t ℓ)

private theorem ec70722_1790_1_2449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1207 ec70722_1790_1_1085) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2277 p σ m ν t ℓ (ec70722_1790_1_2399 p σ m ν t ℓ)

private theorem ec70722_1790_1_2459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1357 ec70722_1790_1_1341) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1863 p σ m ν t ℓ (ec70722_1790_1_2449 p σ m ν t ℓ)

private theorem ec70722_1790_1_2460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1167 ec70722_1790_1_1283) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2329 p σ m ν t ℓ (ec70722_1790_1_2427 p σ m ν t ℓ)

private theorem ec70722_1790_1_2465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1073 ec70722_1790_1_1063) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2417 p σ m ν t ℓ (ec70722_1790_1_2415 p σ m ν t ℓ)

private theorem ec70722_1790_1_2472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1369 ec70722_1790_1_1395) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2440 p σ m ν t ℓ (ec70722_1790_1_2442 p σ m ν t ℓ)

private theorem ec70722_1790_1_2473 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1401 ec70722_1790_1_1377) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2428 p σ m ν t ℓ (ec70722_1790_1_2460 p σ m ν t ℓ)

private theorem ec70722_1790_1_2474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1459 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1449 ec70722_1790_1_1459) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1566 p σ m ν t ℓ ec70722_1790_1_1449 ec70722_1790_1_1459 Bool.false Bool.false (ec70722_1790_1_2473 p σ m ν t ℓ)

private theorem ec70722_1790_1_2475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1363 ec70722_1790_1_1420) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2439 p σ m ν t ℓ (ec70722_1790_1_2459 p σ m ν t ℓ)

private theorem ec70722_1790_1_2480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1350 ec70722_1790_1_1298) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2446 p σ m ν t ℓ (ec70722_1790_1_2465 p σ m ν t ℓ)

private theorem ec70722_1790_1_2481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1441 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1415 ec70722_1790_1_1441) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1566 p σ m ν t ℓ ec70722_1790_1_1415 ec70722_1790_1_1441 Bool.true Bool.false (ec70722_1790_1_2480 p σ m ν t ℓ)

private theorem ec70722_1790_1_2486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1449 ec70722_1790_1_1459) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2474 p σ m ν t ℓ (ec70722_1790_1_2475 p σ m ν t ℓ)

private theorem ec70722_1790_1_2487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1415 ec70722_1790_1_1441) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2481 p σ m ν t ℓ (ec70722_1790_1_2472 p σ m ν t ℓ)

private theorem ec70722_1790_1_2488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1568 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1496 ec70722_1790_1_1568) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1566 p σ m ν t ℓ ec70722_1790_1_1496 ec70722_1790_1_1568 Bool.true Bool.false (ec70722_1790_1_2487 p σ m ν t ℓ)

private theorem ec70722_1790_1_2493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1496 ec70722_1790_1_1568) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2488 p σ m ν t ℓ (ec70722_1790_1_2486 p σ m ν t ℓ)

private theorem ec70722_1790_1_2494_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1580 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1578 ec70722_1790_1_1580) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1605 p σ m ν t ℓ (ec70722_1790_1_2493 p σ m ν t ℓ)

end OAI.NumberTheory.ABC.Effective.Fold.Pad
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2494_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2494_q842_oai
