-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2478_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:31:50.566661+00:00
-- url     : https://prove2.me/submissions/4952b73d-ece3-40d4-8fe8-3ab062f794e8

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
import Theorems.hex_fa.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_q842
import Theorems.hex_d0.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_1f.hex_24.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_q842
import Theorems.hex_c9.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_q842
import Theorems.hex_7b.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_q842
import Theorems.hex_e5.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_q842
import Theorems.hex_7a.hex_15.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_q842
import Theorems.hex_b3.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_q842
import Theorems.hex_65.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_q842
import Theorems.hex_5c.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_q842
import Theorems.hex_a4.hex_f8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_q842
import Theorems.hex_52.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_q842
import Theorems.hex_d2.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_q842
import Theorems.hex_af.hex_69.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_q842
import Theorems.hex_5c.hex_ee.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_4e.hex_eb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842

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

private theorem ec70722_1642_1_272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_1642_1_270 p σ m)

private theorem ec70722_1642_1_278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_1642_1_270 p σ m)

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

private theorem ec70722_1642_1_295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_88 (ec70722_1642_1_256 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_88 ec70722_1642_1_9 (ec70722_1642_1_256 p σ m) (ec70722_1642_1_291 p σ m)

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

private theorem ec70722_1642_1_358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1642_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_94 ec70722_1642_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_269 p σ m ec70722_1642_1_54 ec70722_1642_1_11 (ec70722_1642_1_227 p m) (ec70722_1642_1_354 p σ m)

private theorem ec70722_1642_1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1642_1_11)) (Nat.mul (nat_lit 10) ec70722_1642_1_132) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_272 p σ m ec70722_1642_1_11 ec70722_1642_1_132 (nat_lit 10) (ec70722_1642_1_358 p σ m)

private theorem ec70722_1642_1_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) ec70722_1642_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1642_1_94 ec70722_1642_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_266 p σ m ec70722_1642_1_49 ec70722_1642_1_14 (ec70722_1642_1_223 p m) (ec70722_1642_1_357 p σ m)

private theorem ec70722_1642_1_365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1642_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_94 ec70722_1642_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_269 p σ m ec70722_1642_1_49 ec70722_1642_1_14 (ec70722_1642_1_223 p m) (ec70722_1642_1_357 p σ m)

private theorem ec70722_1642_1_366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_49 (ec70722_1642_1_223 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_49 ec70722_1642_1_14 (ec70722_1642_1_223 p m) (ec70722_1642_1_357 p σ m)

private theorem ec70722_1642_1_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) ec70722_1642_1_14 ec70722_1642_1_130 → @Eq Real ec70722_1642_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1642_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_134 ec70722_1642_1_130) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_278 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1642_1_11) ec70722_1642_1_14 ec70722_1642_1_134 ec70722_1642_1_130 (ec70722_1642_1_363 p σ m)

private theorem ec70722_1642_1_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_47 (ec70722_1642_1_210 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_47 ec70722_1642_1_8 (ec70722_1642_1_210 p m) (ec70722_1642_1_366 p σ m)

private theorem ec70722_1642_1_369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) ec70722_1642_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1642_1_94 ec70722_1642_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_266 p σ m ec70722_1642_1_47 ec70722_1642_1_8 (ec70722_1642_1_210 p m) (ec70722_1642_1_366 p σ m)

private theorem ec70722_1642_1_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_45 (ec70722_1642_1_199 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_45 (ec70722_1642_1_24 m) (ec70722_1642_1_199 p) (ec70722_1642_1_368 p σ m)

private theorem ec70722_1642_1_375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_40 ec70722_1642_1_174 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_40 (ec70722_1642_1_85 p) ec70722_1642_1_174 (ec70722_1642_1_374 p σ m)

private theorem ec70722_1642_1_381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_36 ec70722_1642_1_123 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_36 ec70722_1642_1_87 ec70722_1642_1_123 (ec70722_1642_1_375 p σ m)

private theorem ec70722_1642_1_385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_30 ec70722_1642_1_79 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_30 ec70722_1642_1_63 ec70722_1642_1_79 (ec70722_1642_1_381 p σ m)

private theorem ec70722_1642_1_388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_19 ec70722_1642_1_58 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_19 ec70722_1642_1_16 ec70722_1642_1_58 (ec70722_1642_1_385 p σ m)

private theorem ec70722_1642_1_395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_5 ec70722_1642_1_35 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_5 ec70722_1642_1_25 ec70722_1642_1_35 (ec70722_1642_1_388 p σ m)

private theorem ec70722_1642_1_403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1642_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_94 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_269 p σ m (nat_lit 1) ec70722_1642_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 543506214516)) (ec70722_1642_1_395 p σ m)

private theorem ec70722_1642_1_412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1642_1_13)) (Nat.mul (nat_lit 10) ec70722_1642_1_99) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_272 p σ m ec70722_1642_1_13 ec70722_1642_1_99 (nat_lit 10) (ec70722_1642_1_403 p σ m)

private theorem ec70722_1642_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1642_1_14) ec70722_1642_1_131 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_26 ec70722_1642_1_14)) (Nat.add ec70722_1642_1_102 ec70722_1642_1_131) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec70722_1642_1_270 p σ m) ec70722_1642_1_26 ec70722_1642_1_14 ec70722_1642_1_102 ec70722_1642_1_131 (ec70722_1642_1_412 p σ m)

private theorem ec70722_1642_1_442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @Eq Real ec70722_1642_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1642_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_134 ec70722_1642_1_130) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_367 p σ m (ec70722_1642_1_364 p σ m)

private theorem ec70722_1642_1_443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_134 ec70722_1642_1_130) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_442 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec70722_1642_1_454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_26 ec70722_1642_1_14)) (Nat.add ec70722_1642_1_102 ec70722_1642_1_131) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_420 p σ m (ec70722_1642_1_365 p σ m)

private theorem ec70722_1642_1_455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) ec70722_1642_1_8 ec70722_1642_1_129 → @Eq Real ec70722_1642_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_26 ec70722_1642_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_180 ec70722_1642_1_129) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_278 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_26 ec70722_1642_1_14) ec70722_1642_1_8 ec70722_1642_1_180 ec70722_1642_1_129 (ec70722_1642_1_454 p σ m)

private theorem ec70722_1642_1_478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @Eq Real ec70722_1642_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_26 ec70722_1642_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_180 ec70722_1642_1_129) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_455 p σ m (ec70722_1642_1_369 p σ m)

private theorem ec70722_1642_1_479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_180 ec70722_1642_1_129) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_478 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec70722_1790_1_145 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

private theorem ec70722_1790_1_171 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70722_1790_1_129), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70722_1790_1_129 s ec70722_1790_1_129 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 12) ec70722_1790_1_129

private theorem ec70722_1790_1_182 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70722_1790_1_129) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70722_1790_1_129 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70722_1790_1_129 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_129 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 12) ec70722_1790_1_129

private theorem ec70722_1790_1_185 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70722_1790_1_129) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70722_1790_1_129 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70722_1790_1_129 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_129 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 12) ec70722_1790_1_129

private theorem ec70722_1790_1_200 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70722_1790_1_129) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70722_1790_1_129 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70722_1790_1_129 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 12) ec70722_1790_1_129

private theorem ec70722_1790_1_205 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70722_1790_1_129) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70722_1790_1_129 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70722_1790_1_129 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec70722_1790_1_129 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70722_1790_1_129 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 12) ec70722_1790_1_129

private theorem ec70722_1790_1_272 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec70722_1790_1_424 :
    ∀ (m : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec70722_1790_1_374 (ec70722_1790_1_42 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1790_1_374 (ec70722_1790_1_42 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 ec70722_1790_1_374 (ec70722_1790_1_42 m)

private theorem ec70722_1790_1_466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec70722_1790_1_362 ec70722_1790_1_65) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec70722_1790_1_65) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec70722_1790_1_65) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec70722_1790_1_362 ec70722_1790_1_65 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec70722_1790_1_482 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec70722_1790_1_374) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec70722_1790_1_87)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec70722_1790_1_374 ec70722_1790_1_87 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))

private theorem ec70722_1790_1_549 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70722_1790_1_78 ec70722_1790_1_509 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70722_1790_1_78 ec70722_1790_1_509) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_78 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 12) ec70722_1790_1_78 ec70722_1790_1_509

private theorem ec70722_1790_1_550 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70722_1790_1_78 ec70722_1790_1_509 ec70722_1790_1_78 ec70722_1790_1_509 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 12) ec70722_1790_1_78 ec70722_1790_1_509

private theorem ec70722_1790_1_552 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70722_1790_1_78 ec70722_1790_1_509 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70722_1790_1_78 ec70722_1790_1_509) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_78 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 12) ec70722_1790_1_78 ec70722_1790_1_509

private theorem ec70722_1790_1_656 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607 ec70722_1790_1_77 ec70722_1790_1_607 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607

private theorem ec70722_1790_1_660 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607

private theorem ec70722_1790_1_662 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607

private theorem ec70722_1790_1_770 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70722_1790_1_129 (ec70722_1790_1_705 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70722_1790_1_129 (ec70722_1790_1_705 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_129 d) :=
  fun (m : Nat) ↦ ec70722_1790_1_185 (ec70722_1790_1_705 m)

private theorem ec70722_1790_1_771 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70722_1790_1_129 (ec70722_1790_1_705 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70722_1790_1_129 (ec70722_1790_1_705 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_129 d) :=
  fun (m : Nat) ↦ ec70722_1790_1_182 (ec70722_1790_1_705 m)

private theorem ec70722_1790_1_775 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70722_1790_1_129 (ec70722_1790_1_705 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70722_1790_1_129 (ec70722_1790_1_705 m) d t :=
  fun (m : Nat) ↦ ec70722_1790_1_200 (ec70722_1790_1_705 m)

private theorem ec70722_1790_1_777 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70722_1790_1_129 (ec70722_1790_1_705 m) ec70722_1790_1_129 (ec70722_1790_1_705 m) :=
  fun (m : Nat) ↦ ec70722_1790_1_171 (ec70722_1790_1_705 m)

private theorem ec70722_1790_1_781 :
    ∀ (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_778 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_778 m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_778 m) (Nat.add k l) (Bool.or s t) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_1790_1_778 m)

private theorem ec70722_1790_1_782 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_778 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec70722_1790_1_778 m)

private theorem ec70722_1790_1_946 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70722_1790_1_78 ec70722_1790_1_509 ec70722_1790_1_19 ec70722_1790_1_253 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 12) ec70722_1790_1_78 ec70722_1790_1_509 ec70722_1790_1_19 ec70722_1790_1_374 ec70722_1790_1_253 ec70722_1790_1_550

private theorem ec70722_1790_1_1082 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607 ec70722_1790_1_22 ec70722_1790_1_228 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607 ec70722_1790_1_22 ec70722_1790_1_512 ec70722_1790_1_228 ec70722_1790_1_656

private theorem ec70722_1790_1_1188 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70722_1790_1_129 (ec70722_1790_1_705 m) ec70722_1790_1_78 (ec70722_1790_1_654 m) :=
  fun (m : Nat) ↦ ec70722_1790_1_775 m ec70722_1790_1_78 (ec70722_1790_1_42 m) (ec70722_1790_1_654 m) (ec70722_1790_1_777 m)

private theorem ec70722_1790_1_1322 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70722_1790_1_129 (ec70722_1790_1_705 m) ec70722_1790_1_19 ec70722_1790_1_426 :=
  fun (m : Nat) ↦ ec70722_1790_1_775 m ec70722_1790_1_19 (ec70722_1790_1_472 m) ec70722_1790_1_426 (ec70722_1790_1_1188 m)

private theorem ec70722_1790_1_1479 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_1790_1_512 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607 (Nat.add ec70722_1790_1_271 ec70722_1790_1_367) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_1790_1_512 (nat_lit 0) (ec70722_1790_1_85 ec70722_1790_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec70722_1790_1_659) (ec70722_1790_1_662 ec70722_1790_1_22 ec70722_1790_1_512 ec70722_1790_1_228 ec70722_1790_1_656) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec70722_1790_1_659 ec70722_1790_1_271 ec70722_1790_1_367 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec70722_1790_1_659 ec70722_1790_1_179 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec70722_1790_1_659 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_1790_1_87 (nat_lit 0) ec70722_1790_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec70722_1790_1_659) (ec70722_1790_1_660 (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec70722_1790_1_1082) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec70722_1790_1_659 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec70722_1790_1_87) ec70722_1790_1_512 ec70722_1790_1_190 ec70722_1790_1_199 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_1790_1_659 ec70722_1790_1_87 ec70722_1790_1_122 (nat_lit 10000000000) (ec70722_1790_1_662 (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec70722_1790_1_1082)) (ec70722_1790_1_660 ec70722_1790_1_22 ec70722_1790_1_512 ec70722_1790_1_228 ec70722_1790_1_656) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec70722_1790_1_512 ec70722_1790_1_87 Bool.false (nat_lit 10000000000) (nat_lit 0) ec70722_1790_1_466)))

private theorem ec70722_1790_1_1483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70722_1790_1_512) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_68 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec70722_1790_1_512 (ec70722_1790_1_68 p) (OAI.NumberTheory.ABC.Effective.Params.s_lo p) ec70722_1790_1_1479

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

private theorem ec70722_1790_1_1563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec70722_1790_1_1556 p σ m ν t ℓ)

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

private theorem ec70722_1790_1_1579 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_1790_1_472 m) :=
  fun (m : Nat) ↦ ec70722_1790_1_205 (ec70722_1790_1_705 m) (Nat.add ec70722_1790_1_216 ec70722_1790_1_598) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_1790_1_472 m) (nat_lit 0) ec70722_1790_1_263 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec70722_1790_1_778 m)) (ec70722_1790_1_771 m ec70722_1790_1_19 (ec70722_1790_1_472 m) ec70722_1790_1_426 (ec70722_1790_1_1188 m)) (nat_lit 0) ((by decide +kernel)) (ec70722_1790_1_781 m ec70722_1790_1_216 ec70722_1790_1_598 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_1790_1_778 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_1790_1_374 (nat_lit 0) ec70722_1790_1_186 (ec70722_1790_1_782 m) (ec70722_1790_1_770 m (nat_lit 1) ec70722_1790_1_374 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec70722_1790_1_1322 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 12) ec70722_1790_1_78 ec70722_1790_1_509 (Nat.add ec70722_1790_1_268 ec70722_1790_1_379) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_1790_1_374 (nat_lit 0) (ec70722_1790_1_103 ec70722_1790_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec70722_1790_1_551) (ec70722_1790_1_549 ec70722_1790_1_19 ec70722_1790_1_374 ec70722_1790_1_253 ec70722_1790_1_550) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec70722_1790_1_551 ec70722_1790_1_268 ec70722_1790_1_379 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec70722_1790_1_551 ec70722_1790_1_170 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec70722_1790_1_551 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_1790_1_87 (nat_lit 0) ec70722_1790_1_112 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec70722_1790_1_551) (ec70722_1790_1_552 (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec70722_1790_1_946) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec70722_1790_1_551 ec70722_1790_1_152 ec70722_1790_1_374 ec70722_1790_1_198 ec70722_1790_1_176 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_1790_1_551 ec70722_1790_1_87 ec70722_1790_1_138 (nat_lit 2) (ec70722_1790_1_549 (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec70722_1790_1_946)) (ec70722_1790_1_552 ec70722_1790_1_19 ec70722_1790_1_374 ec70722_1790_1_253 ec70722_1790_1_550) ec70722_1790_1_482)))) (ec70722_1790_1_781 m ec70722_1790_1_331 ec70722_1790_1_508 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_1790_1_778 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_1790_1_42 m) (nat_lit 0) ec70722_1790_1_302 (ec70722_1790_1_782 m) (ec70722_1790_1_770 m ec70722_1790_1_78 (ec70722_1790_1_42 m) (ec70722_1790_1_654 m) (ec70722_1790_1_777 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 m).1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_1790_1_778 m) (ec70722_1790_1_423 m) (ec70722_1790_1_472 m) ec70722_1790_1_411 ec70722_1790_1_226 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec70722_1790_1_778 m) ec70722_1790_1_374 (ec70722_1790_1_42 m) ec70722_1790_1_207 ec70722_1790_1_308 (ec70722_1790_1_771 m (nat_lit 1) ec70722_1790_1_374 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec70722_1790_1_1322 m)) (ec70722_1790_1_771 m ec70722_1790_1_78 (ec70722_1790_1_42 m) (ec70722_1790_1_654 m) (ec70722_1790_1_777 m))) (ec70722_1790_1_770 m ec70722_1790_1_19 (ec70722_1790_1_472 m) ec70722_1790_1_426 (ec70722_1790_1_1188 m)) (ec70722_1790_1_424 m))))

private theorem ec70722_1790_1_1586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_707 (ec70722_1790_1_1549 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_707 ec70722_1790_1_48 (ec70722_1790_1_1549 p σ m ν t ℓ) (ec70722_1790_1_1555 p σ m ν t ℓ)

private theorem ec70722_1790_1_1599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_702 (ec70722_1790_1_1547 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_702 ec70722_1790_1_41 (ec70722_1790_1_1547 p σ m ν t ℓ) (ec70722_1790_1_1586 p σ m ν t ℓ)

private theorem ec70722_1790_1_1613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_44 ec70722_1790_1_829 → @Eq Real ec70722_1790_1_44 ec70722_1790_1_99 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1038 ec70722_1790_1_829) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1561 p σ m ν t ℓ ec70722_1790_1_99 ec70722_1790_1_44 ec70722_1790_1_1038 ec70722_1790_1_829 (ec70722_1790_1_1560 p σ m ν t ℓ ec70722_1790_1_48 ec70722_1790_1_1037 (nat_lit 10) (ec70722_1790_1_1552 p σ m ν t ℓ ec70722_1790_1_707 ec70722_1790_1_48 (ec70722_1790_1_1549 p σ m ν t ℓ) (ec70722_1790_1_1555 p σ m ν t ℓ)))

private theorem ec70722_1790_1_1631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_688 (ec70722_1790_1_1544 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_688 (ec70722_1790_1_98 m) (ec70722_1790_1_1544 p σ m ν t ℓ) (ec70722_1790_1_1599 p σ m ν t ℓ)

private theorem ec70722_1790_1_1653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_677 (ec70722_1790_1_1535 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_677 ec70722_1790_1_39 (ec70722_1790_1_1535 p σ m ν t ℓ) (ec70722_1790_1_1631 p σ m ν t ℓ)

private theorem ec70722_1790_1_1684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1790_1_40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_730 ec70722_1790_1_668) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1552 p σ m ν t ℓ ec70722_1790_1_668 ec70722_1790_1_40 (ec70722_1790_1_1517 p σ m ν t ℓ) (ec70722_1790_1_1653 p σ m ν t ℓ)

private theorem ec70722_1790_1_1685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_668 (ec70722_1790_1_1517 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_668 ec70722_1790_1_40 (ec70722_1790_1_1517 p σ m ν t ℓ) (ec70722_1790_1_1653 p σ m ν t ℓ)

private theorem ec70722_1790_1_1700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1790_1_40)) (Nat.mul (nat_lit 10) ec70722_1790_1_1014) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1560 p σ m ν t ℓ ec70722_1790_1_40 ec70722_1790_1_1014 (nat_lit 10) (ec70722_1790_1_1684 p σ m ν t ℓ)

private theorem ec70722_1790_1_1709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_666 (ec70722_1790_1_1499 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_666 (ec70722_1790_1_115 p) (ec70722_1790_1_1499 p σ m ν t ℓ) (ec70722_1790_1_1685 p σ m ν t ℓ)

private theorem ec70722_1790_1_1710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (ec70722_1790_1_115 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_730 ec70722_1790_1_666) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1554 p σ m ν t ℓ ec70722_1790_1_666 (ec70722_1790_1_115 p) (ec70722_1790_1_1499 p σ m ν t ℓ) (ec70722_1790_1_1685 p σ m ν t ℓ)

private theorem ec70722_1790_1_1713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1790_1_44) ec70722_1790_1_830 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1790_1_91 ec70722_1790_1_44)) (Nat.add ec70722_1790_1_1019 ec70722_1790_1_830) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1563 p σ m ν t ℓ ec70722_1790_1_91 ec70722_1790_1_44 ec70722_1790_1_1019 ec70722_1790_1_830 (ec70722_1790_1_1700 p σ m ν t ℓ)

private theorem ec70722_1790_1_1735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (ec70722_1790_1_472 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_730 ec70722_1790_1_655) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1554 p σ m ν t ℓ ec70722_1790_1_655 (ec70722_1790_1_472 m) (ec70722_1790_1_1492 p σ m ν t ℓ) (ec70722_1790_1_1709 p σ m ν t ℓ)

private theorem ec70722_1790_1_1737 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_655 (ec70722_1790_1_1492 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_655 (ec70722_1790_1_472 m) (ec70722_1790_1_1492 p σ m ν t ℓ) (ec70722_1790_1_1709 p σ m ν t ℓ)

private theorem ec70722_1790_1_1746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_155 ec70722_1790_1_755 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_1790_1_472 m) ec70722_1790_1_155) (Nat.add ec70722_1790_1_1009 ec70722_1790_1_755) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1567 p σ m ν t ℓ ec70722_1790_1_155 ec70722_1790_1_1009 ec70722_1790_1_755 (ec70722_1790_1_1735 p σ m ν t ℓ)

private theorem ec70722_1790_1_1760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_628 (ec70722_1790_1_1489 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_628 (ec70722_1790_1_100 ν) (ec70722_1790_1_1489 p σ m ν t ℓ) (ec70722_1790_1_1737 p σ m ν t ℓ)

private theorem ec70722_1790_1_1780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_619 (ec70722_1790_1_1480 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_619 (ec70722_1790_1_489 m) (ec70722_1790_1_1480 p σ m ν t ℓ) (ec70722_1790_1_1760 p σ m ν t ℓ)

private theorem ec70722_1790_1_1806 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_609 (ec70722_1790_1_1476 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_609 (ec70722_1790_1_470 m) (ec70722_1790_1_1476 p σ m ν t ℓ) (ec70722_1790_1_1780 p σ m ν t ℓ)

private theorem ec70722_1790_1_1819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_599 (ec70722_1790_1_1473 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_599 (ec70722_1790_1_46 p) (ec70722_1790_1_1473 p σ m ν t ℓ) (ec70722_1790_1_1806 p σ m ν t ℓ)

private theorem ec70722_1790_1_1840 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_592 (ec70722_1790_1_1468 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_592 ec70722_1790_1_47 (ec70722_1790_1_1468 p σ m ν t ℓ) (ec70722_1790_1_1819 p σ m ν t ℓ)

private theorem ec70722_1790_1_1860 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_581 (ec70722_1790_1_1463 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_581 (ec70722_1790_1_425 p) (ec70722_1790_1_1463 p σ m ν t ℓ) (ec70722_1790_1_1840 p σ m ν t ℓ)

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

private theorem ec70722_1790_1_2002 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_494 (ec70722_1790_1_1405 p σ m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_494 (ec70722_1790_1_400 p) (ec70722_1790_1_1405 p σ m t ℓ) (ec70722_1790_1_1983 p σ m ν t ℓ)

private theorem ec70722_1790_1_2022 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_477 (ec70722_1790_1_1393 p σ m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_477 (ec70722_1790_1_491 p) (ec70722_1790_1_1393 p σ m t ℓ) (ec70722_1790_1_2002 p σ m ν t ℓ)

private theorem ec70722_1790_1_2049 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_459 (ec70722_1790_1_1382 p σ m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_459 (ec70722_1790_1_106 p) (ec70722_1790_1_1382 p σ m t ℓ) (ec70722_1790_1_2022 p σ m ν t ℓ)

private theorem ec70722_1790_1_2062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_450 (ec70722_1790_1_1376 p σ m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_450 (ec70722_1790_1_27 σ) (ec70722_1790_1_1376 p σ m t ℓ) (ec70722_1790_1_2049 p σ m ν t ℓ)

private theorem ec70722_1790_1_2097 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_442 (ec70722_1790_1_1371 p σ m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_442 (ec70722_1790_1_326 p σ) (ec70722_1790_1_1371 p σ m t ℓ) (ec70722_1790_1_2062 p σ m ν t ℓ)

private theorem ec70722_1790_1_2113 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_418 (ec70722_1790_1_1353 p σ m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_418 (ec70722_1790_1_420 σ) (ec70722_1790_1_1353 p σ m t ℓ) (ec70722_1790_1_2097 p σ m ν t ℓ)

private theorem ec70722_1790_1_2123 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_399 (ec70722_1790_1_1316 p σ m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_399 (ec70722_1790_1_594 p) (ec70722_1790_1_1316 p σ m t ℓ) (ec70722_1790_1_2113 p σ m ν t ℓ)

private theorem ec70722_1790_1_2134 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_361 (ec70722_1790_1_1244 p m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_361 (ec70722_1790_1_765 p σ) (ec70722_1790_1_1244 p m t ℓ) (ec70722_1790_1_2123 p σ m ν t ℓ)

private theorem ec70722_1790_1_2144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_347 (ec70722_1790_1_1216 p m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_347 ec70722_1790_1_44 (ec70722_1790_1_1216 p m t ℓ) (ec70722_1790_1_2134 p σ m ν t ℓ)

private theorem ec70722_1790_1_2145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) ec70722_1790_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_730 ec70722_1790_1_347) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1554 p σ m ν t ℓ ec70722_1790_1_347 ec70722_1790_1_44 (ec70722_1790_1_1216 p m t ℓ) (ec70722_1790_1_2134 p σ m ν t ℓ)

private theorem ec70722_1790_1_2146 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1790_1_44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_730 ec70722_1790_1_347) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1552 p σ m ν t ℓ ec70722_1790_1_347 ec70722_1790_1_44 (ec70722_1790_1_1216 p m t ℓ) (ec70722_1790_1_2134 p σ m ν t ℓ)

private theorem ec70722_1790_1_2157 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_327 (ec70722_1790_1_1098 m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_327 (ec70722_1790_1_455 p t ℓ) (ec70722_1790_1_1098 m) (ec70722_1790_1_2144 p σ m ν t ℓ)

private theorem ec70722_1790_1_2167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_307 (ec70722_1790_1_1084 m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_307 ec70722_1790_1_45 (ec70722_1790_1_1084 m) (ec70722_1790_1_2157 p σ m ν t ℓ)

private theorem ec70722_1790_1_2168 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) ec70722_1790_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_730 ec70722_1790_1_307) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1554 p σ m ν t ℓ ec70722_1790_1_307 ec70722_1790_1_45 (ec70722_1790_1_1084 m) (ec70722_1790_1_2157 p σ m ν t ℓ)

private theorem ec70722_1790_1_2179 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_238 (ec70722_1790_1_1060 m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_238 (ec70722_1790_1_42 m) (ec70722_1790_1_1060 m) (ec70722_1790_1_2167 p σ m ν t ℓ)

private theorem ec70722_1790_1_2195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_1790_1_490 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_730 ec70722_1790_1_181) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1552 p σ m ν t ℓ ec70722_1790_1_181 (ec70722_1790_1_490 m) ec70722_1790_1_907 (ec70722_1790_1_2179 p σ m ν t ℓ)

private theorem ec70722_1790_1_2196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_181 ec70722_1790_1_907 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_181 (ec70722_1790_1_490 m) ec70722_1790_1_907 (ec70722_1790_1_2179 p σ m ν t ℓ)

private theorem ec70722_1790_1_2202 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real ec70722_1790_1_44 ec70722_1790_1_99 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1038 ec70722_1790_1_829) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1613 p σ m ν t ℓ (ec70722_1790_1_2145 p σ m ν t ℓ)

private theorem ec70722_1790_1_2203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1038 ec70722_1790_1_829) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2202 p σ m ν t ℓ ec70722_1790_1_145

private theorem ec70722_1790_1_2205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1790_1_527) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_730 ec70722_1790_1_134) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1552 p σ m ν t ℓ ec70722_1790_1_134 ec70722_1790_1_527 ec70722_1790_1_671 (ec70722_1790_1_2196 p σ m ν t ℓ)

private theorem ec70722_1790_1_2206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_134 ec70722_1790_1_671 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_134 ec70722_1790_1_527 ec70722_1790_1_671 (ec70722_1790_1_2196 p σ m ν t ℓ)

private theorem ec70722_1790_1_2208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70722_1790_1_490 m))) (Nat.mul (nat_lit 65536) ec70722_1790_1_800) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1560 p σ m ν t ℓ (ec70722_1790_1_490 m) ec70722_1790_1_800 (nat_lit 65536) (ec70722_1790_1_2195 p σ m ν t ℓ)

private theorem ec70722_1790_1_2214 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 24438363914239)) ec70722_1790_1_1226) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1562 p σ m ν t ℓ ec70722_1790_1_1226 Bool.false (nat_lit 24438363914239) (ec70722_1790_1_2203 p σ m ν t ℓ)

private theorem ec70722_1790_1_2220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_51 ec70722_1790_1_503 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_51 ec70722_1790_1_389 ec70722_1790_1_503 (ec70722_1790_1_2206 p σ m ν t ℓ)

private theorem ec70722_1790_1_2222 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (ec70722_1790_1_115 p) ec70722_1790_1_1013 → @LE.le Real Real.instLE ec70722_1790_1_527 (ec70722_1790_1_115 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_784 ec70722_1790_1_1013) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1559 p σ m ν t ℓ ec70722_1790_1_527 (ec70722_1790_1_115 p) ec70722_1790_1_784 ec70722_1790_1_1013 (ec70722_1790_1_2205 p σ m ν t ℓ)

private theorem ec70722_1790_1_2223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (ec70722_1790_1_483 m ec70722_1790_1_155) ec70722_1790_1_1154 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70722_1790_1_490 m)) (ec70722_1790_1_483 m ec70722_1790_1_155) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_804 ec70722_1790_1_1154) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1558 p σ m ν t ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70722_1790_1_490 m)) (ec70722_1790_1_483 m ec70722_1790_1_155) ec70722_1790_1_804 ec70722_1790_1_1154 (ec70722_1790_1_2208 p σ m ν t ℓ)

private theorem ec70722_1790_1_2228 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ) ec70722_1790_1_31 ec70722_1790_1_217 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1553 p σ m ν t ℓ ec70722_1790_1_31 ec70722_1790_1_374 ec70722_1790_1_217 (ec70722_1790_1_2220 p σ m ν t ℓ)

private theorem ec70722_1790_1_2243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7931071955075392) ec70722_1790_1_730 (ec70722_1790_1_1550 p σ m ν t ℓ)) ec70722_1790_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_730 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1554 p σ m ν t ℓ (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7931071955075392)) (ec70722_1790_1_2228 p σ m ν t ℓ)

private theorem ec70722_1790_1_2251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec70722_1790_1_87) (Nat.mul (nat_lit 1048576) ec70722_1790_1_743) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1569 p σ m ν t ℓ (nat_lit 1048576) (ec70722_1790_1_2243 p σ m ν t ℓ)

private theorem ec70722_1790_1_2263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1790_1_91 ec70722_1790_1_44)) (Nat.add ec70722_1790_1_1019 ec70722_1790_1_830) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1713 p σ m ν t ℓ (ec70722_1790_1_2146 p σ m ν t ℓ)

private theorem ec70722_1790_1_2270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_45 ec70722_1790_1_813 → @Eq Real ec70722_1790_1_45 ec70722_1790_1_227 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1200 ec70722_1790_1_813) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1561 p σ m ν t ℓ ec70722_1790_1_227 ec70722_1790_1_45 ec70722_1790_1_1200 ec70722_1790_1_813 (ec70722_1790_1_2263 p σ m ν t ℓ)

private theorem ec70722_1790_1_2286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real Real.instLE ec70722_1790_1_527 (ec70722_1790_1_115 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_784 ec70722_1790_1_1013) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2222 p σ m ν t ℓ (ec70722_1790_1_1710 p σ m ν t ℓ)

private theorem ec70722_1790_1_2290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_784 ec70722_1790_1_1013) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2286 p σ m ν t ℓ (ec70722_1790_1_1483 p)

private theorem ec70722_1790_1_2293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 24438363914239)) ec70722_1790_1_1165) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1562 p σ m ν t ℓ ec70722_1790_1_1165 Bool.false (nat_lit 24438363914239) (ec70722_1790_1_2290 p σ m ν t ℓ)

private theorem ec70722_1790_1_2297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1282 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1173 ec70722_1790_1_1282) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1566 p σ m ν t ℓ ec70722_1790_1_1173 ec70722_1790_1_1282 Bool.false Bool.true (ec70722_1790_1_2293 p σ m ν t ℓ)

private theorem ec70722_1790_1_2315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1556 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_1790_1_472 m) ec70722_1790_1_155) (Nat.add ec70722_1790_1_1009 ec70722_1790_1_755) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1746 p σ m ν t ℓ (ec70722_1790_1_2251 p σ m ν t ℓ)

private theorem ec70722_1790_1_2407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real ec70722_1790_1_45 ec70722_1790_1_227 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1200 ec70722_1790_1_813) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2270 p σ m ν t ℓ (ec70722_1790_1_2168 p σ m ν t ℓ)

private theorem ec70722_1790_1_2408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1200 ec70722_1790_1_813) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2407 p σ m ν t ℓ ec70722_1790_1_272

private theorem ec70722_1790_1_2409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 24438363914239)) ec70722_1790_1_1294) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1562 p σ m ν t ℓ ec70722_1790_1_1294 Bool.false (nat_lit 24438363914239) (ec70722_1790_1_2408 p σ m ν t ℓ)

private theorem ec70722_1790_1_2414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1227 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1299 ec70722_1790_1_1227) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1566 p σ m ν t ℓ ec70722_1790_1_1299 ec70722_1790_1_1227 Bool.false Bool.false (ec70722_1790_1_2409 p σ m ν t ℓ)

private theorem ec70722_1790_1_2430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70722_1790_1_490 m)) (ec70722_1790_1_483 m ec70722_1790_1_155) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_804 ec70722_1790_1_1154) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2223 p σ m ν t ℓ (ec70722_1790_1_2315 p σ m ν t ℓ)

private theorem ec70722_1790_1_2432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_804 ec70722_1790_1_1154) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2430 p σ m ν t ℓ ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec70722_1790_1_472 m)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_1790_1_472 m) (ec70722_1790_1_1579 m)))

private theorem ec70722_1790_1_2433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 9)) ec70722_1790_1_1278) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1562 p σ m ν t ℓ ec70722_1790_1_1278 Bool.true (nat_lit 9) (ec70722_1790_1_2432 p σ m ν t ℓ)

private theorem ec70722_1790_1_2450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1299 ec70722_1790_1_1227) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2414 p σ m ν t ℓ (ec70722_1790_1_2214 p σ m ν t ℓ)

private theorem ec70722_1790_1_2451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1378 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1387 ec70722_1790_1_1378) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1566 p σ m ν t ℓ ec70722_1790_1_1387 ec70722_1790_1_1378 Bool.false Bool.true (ec70722_1790_1_2450 p σ m ν t ℓ)

private theorem ec70722_1790_1_2461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1173 ec70722_1790_1_1282) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2297 p σ m ν t ℓ (ec70722_1790_1_2433 p σ m ν t ℓ)

private theorem ec70722_1790_1_2477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1387 ec70722_1790_1_1378) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2451 p σ m ν t ℓ (ec70722_1790_1_2461 p σ m ν t ℓ)

private theorem ec70722_1790_1_2478_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) ec70722_1790_1_1487 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1556 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1446 ec70722_1790_1_1487) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1566 p σ m ν t ℓ ec70722_1790_1_1446 ec70722_1790_1_1487 Bool.true Bool.true (ec70722_1790_1_2477 p σ m ν t ℓ)

end OAI.NumberTheory.ABC.Effective.Fold.Pad
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2478_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2478_q842_oai
