-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9193_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:55:16.540503+00:00
-- url     : https://prove2.me/submissions/0334a6b5-46f3-4e46-b212-e80005b7cead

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
import Theorems.hex_01.hex_16.Thm_OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_7855_q842
import Theorems.hex_58.hex_eb.Thm_OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8059_q842
import Theorems.hex_05.hex_46.Thm_OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8445_q842
import Theorems.hex_e6.hex_f5.Thm_OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8557_q842
import Theorems.hex_3e.hex_5a.Thm_OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8622_q842
import Theorems.hex_4a.hex_bf.Thm_OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8652_q842
import Theorems.hex_ad.hex_f9.Thm_OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8660_q842
import Theorems.hex_3f.hex_9e.Thm_OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8676_q842
import Theorems.hex_db.hex_1e.Thm_OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8682_q842
import Theorems.hex_4a.hex_02.Thm_OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9165_q842
import Theorems.hex_61.hex_db.Thm_OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9166_q842
import Theorems.hex_b1.hex_5c.Thm_OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9167_q842
import Theorems.hex_cc.hex_b9.Thm_OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9168_q842
import Theorems.hex_94.hex_0f.Thm_OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9191_q842
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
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
import Theorems.hex_5c.hex_ee.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_q842
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_cf.hex_b6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_abs_rules_q842
import Theorems.hex_4e.hex_eb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_de.hex_35.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_97.hex_6c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_le_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842
import Theorems.hex_7c.hex_ae.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_splitGuard_q842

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

private theorem ec83087_3436_1_227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_3436_1_216 p L)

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

private theorem ec83087_3436_1_242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_63 (ec83087_3436_1_197 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_63 (ec83087_3436_1_66 p) (ec83087_3436_1_197 p L) (ec83087_3436_1_238 p L)

private theorem ec83087_3436_1_249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_55 (ec83087_3436_1_192 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_55 (ec83087_3436_1_67 p) (ec83087_3436_1_192 p L) (ec83087_3436_1_242 p L)

private theorem ec83087_3436_1_255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_51 (ec83087_3436_1_191 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_51 (ec83087_3436_1_31 p) (ec83087_3436_1_191 p L) (ec83087_3436_1_249 p L)

private theorem ec83087_3436_1_260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_46 (ec83087_3436_1_180 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_46 (ec83087_3436_1_65 p) (ec83087_3436_1_180 p L) (ec83087_3436_1_255 p L)

private theorem ec83087_3436_1_264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_45 (ec83087_3436_1_159 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_45 (ec83087_3436_1_54 p) (ec83087_3436_1_159 L) (ec83087_3436_1_260 p L)

private theorem ec83087_3436_1_268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_44 ec83087_3436_1_10 (ec83087_3436_1_146 L) (ec83087_3436_1_264 p L)

private theorem ec83087_3436_1_269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_44 (ec83087_3436_1_146 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_44 ec83087_3436_1_10 (ec83087_3436_1_146 L) (ec83087_3436_1_264 p L)

private theorem ec83087_3436_1_270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) ec83087_3436_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_44 ec83087_3436_1_10 (ec83087_3436_1_146 L) (ec83087_3436_1_264 p L)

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

private theorem ec83087_3436_1_280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_36 (ec83087_3436_1_118 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_36 ec83087_3436_1_13 (ec83087_3436_1_118 L) (ec83087_3436_1_274 p L)

private theorem ec83087_3436_1_281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_36) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_36 ec83087_3436_1_13 (ec83087_3436_1_118 L) (ec83087_3436_1_274 p L)

private theorem ec83087_3436_1_282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) ec83087_3436_1_9 ec83087_3436_1_102 → @Eq Real ec83087_3436_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_108 ec83087_3436_1_102) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_221 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_10) ec83087_3436_1_9 ec83087_3436_1_108 ec83087_3436_1_102 (ec83087_3436_1_273 p L)

private theorem ec83087_3436_1_284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_13)) (Nat.mul (nat_lit 10) ec83087_3436_1_98) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_223 p L ec83087_3436_1_13 ec83087_3436_1_98 (nat_lit 10) (ec83087_3436_1_281 p L)

private theorem ec83087_3436_1_286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) ec83087_3436_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_29) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_29 ec83087_3436_1_12 (ec83087_3436_1_96 L) (ec83087_3436_1_280 p L)

private theorem ec83087_3436_1_287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_29 (ec83087_3436_1_96 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_29 ec83087_3436_1_12 (ec83087_3436_1_96 L) (ec83087_3436_1_280 p L)

private theorem ec83087_3436_1_293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_14) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_14 ec83087_3436_1_53 (ec83087_3436_1_48 L) (ec83087_3436_1_287 p L)

private theorem ec83087_3436_1_294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_9) ec83087_3436_1_101 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9)) (Nat.add ec83087_3436_1_100 ec83087_3436_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_3436_1_216 p L) ec83087_3436_1_25 ec83087_3436_1_9 ec83087_3436_1_100 ec83087_3436_1_101 (ec83087_3436_1_284 p L)

private theorem ec83087_3436_1_304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53)) (Nat.mul (nat_lit 594) ec83087_3436_1_91) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_223 p L ec83087_3436_1_53 ec83087_3436_1_91 (nat_lit 594) (ec83087_3436_1_293 p L)

private theorem ec83087_3436_1_311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) ec83087_3436_1_107 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_97 ec83087_3436_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_222 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) ec83087_3436_1_97 ec83087_3436_1_107 (ec83087_3436_1_304 p L)

private theorem ec83087_3436_1_340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real ec83087_3436_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_108 ec83087_3436_1_102) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_282 p L (ec83087_3436_1_276 p L)

private theorem ec83087_3436_1_341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_108 ec83087_3436_1_102) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_340 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec83087_3436_1_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9)) (Nat.add ec83087_3436_1_100 ec83087_3436_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_294 p L (ec83087_3436_1_275 p L)

private theorem ec83087_3436_1_349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) ec83087_3436_1_12 ec83087_3436_1_93 → @Eq Real ec83087_3436_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_153 ec83087_3436_1_93) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_221 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9) ec83087_3436_1_12 ec83087_3436_1_153 ec83087_3436_1_93 (ec83087_3436_1_346 p L)

private theorem ec83087_3436_1_350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_97 ec83087_3436_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_311 p L (ec83087_3436_1_272 p L)

private theorem ec83087_3436_1_351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_97 ec83087_3436_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_350 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec83087_3436_1_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real ec83087_3436_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_153 ec83087_3436_1_93) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_349 p L (ec83087_3436_1_286 p L)

private theorem ec83087_3436_1_373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_153 ec83087_3436_1_93) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_372 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

variable {P : PacketSys (G p.s ℤ)}
  (hL : p.X ^ 100 ≤ L) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
  (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν)

include hL hm fit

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
private theorem ec83087_4450_1_1195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_4450_1_1189 p L m ν)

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
private theorem ec83087_4450_1_1341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_723 (ec83087_4450_1_1178 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_723 (ec83087_4450_1_629 p) (ec83087_4450_1_1178 p L m ν) (ec83087_4450_1_1303 p L m ν)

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
private theorem ec83087_4450_1_1536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_4450_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_480) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_480 ec83087_4450_1_50 (ec83087_4450_1_1098 p L m ν) (ec83087_4450_1_1527 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) ec83087_4450_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_480) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_480 ec83087_4450_1_50 (ec83087_4450_1_1098 p L m ν) (ec83087_4450_1_1527 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_4450_1_50)) (Nat.mul (nat_lit 256) ec83087_4450_1_837) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1196 p L m ν ec83087_4450_1_50 ec83087_4450_1_837 (nat_lit 256) (ec83087_4450_1_1536 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_458 (ec83087_4450_1_1086 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_458 ec83087_4450_1_47 (ec83087_4450_1_1086 p L m ν) (ec83087_4450_1_1535 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) ec83087_4450_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_458) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_458 ec83087_4450_1_47 (ec83087_4450_1_1086 p L m ν) (ec83087_4450_1_1535 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_4450_1_423) ec83087_4450_1_788 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_4450_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_4450_1_423) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_848 ec83087_4450_1_788) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1201 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_4450_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_4450_1_423) ec83087_4450_1_848 ec83087_4450_1_788 (ec83087_4450_1_1541 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_4450_1_47) (Nat.mul (nat_lit 2) ec83087_4450_1_834) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1195 p L m ν ec83087_4450_1_47 ec83087_4450_1_834 (nat_lit 2) (ec83087_4450_1_1543 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_444 (ec83087_4450_1_1079 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_444 (ec83087_4450_1_521 p L m ν) (ec83087_4450_1_1079 p) (ec83087_4450_1_1542 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_50 ec83087_4450_1_840 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) (Nat.add ec83087_4450_1_839 ec83087_4450_1_840) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1200 p L m ν ec83087_4450_1_121 ec83087_4450_1_50 ec83087_4450_1_839 ec83087_4450_1_840 (ec83087_4450_1_1547 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_421 (ec83087_4450_1_1062 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_421 (ec83087_4450_1_452 p) (ec83087_4450_1_1062 p) (ec83087_4450_1_1551 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_4450_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_397) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_397 ec83087_4450_1_51 (ec83087_4450_1_1054 p) (ec83087_4450_1_1555 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_397 (ec83087_4450_1_1054 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_397 ec83087_4450_1_51 (ec83087_4450_1_1054 p) (ec83087_4450_1_1555 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_387 (ec83087_4450_1_1023 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_387 (ec83087_4450_1_455 p) (ec83087_4450_1_1023 p) (ec83087_4450_1_1563 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) ec83087_4450_1_990 → @Eq Real ec83087_4450_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_815 ec83087_4450_1_990) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1194 p L m ν ec83087_4450_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) ec83087_4450_1_815 ec83087_4450_1_990 (ec83087_4450_1_1561 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_364 (ec83087_4450_1_969 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_364 (ec83087_4450_1_645 p) (ec83087_4450_1_969 p) (ec83087_4450_1_1565 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_321 (ec83087_4450_1_953 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_321 (ec83087_4450_1_145 p) (ec83087_4450_1_953 p) (ec83087_4450_1_1573 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_283 (ec83087_4450_1_872 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_283 (ec83087_4450_1_454 p) (ec83087_4450_1_872 p) (ec83087_4450_1_1579 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_245 (ec83087_4450_1_830 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_245 (ec83087_4450_1_153 p) (ec83087_4450_1_830 p) (ec83087_4450_1_1591 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_132 (ec83087_4450_1_720 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_132 (ec83087_4450_1_450 p) (ec83087_4450_1_720 p) (ec83087_4450_1_1596 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) ec83087_4450_1_423 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_63 ec83087_4450_1_423 (ec83087_4450_1_543 p) (ec83087_4450_1_1606 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_4450_1_423) (Nat.mul (nat_lit 406) ec83087_4450_1_784) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1195 p L m ν ec83087_4450_1_423 ec83087_4450_1_784 (nat_lit 406) (ec83087_4450_1_1615 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) (Nat.add ec83087_4450_1_839 ec83087_4450_1_840) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1552 p L m ν (ec83087_4450_1_1537 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_4450_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_4450_1_423) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_848 ec83087_4450_1_788) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1546 p L m ν (ec83087_4450_1_1623 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_848 ec83087_4450_1_788) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1698 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

omit fit hm hL in
private theorem ec83087_4450_1_1732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real ec83087_4450_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_815 ec83087_4450_1_990) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1568 p L m ν (ec83087_4450_1_1679 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_815 ec83087_4450_1_990) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1732 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 12) (nat_lit 2) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel)))

variable (hP : P.Strong p.σ.a p.q)
include hP

omit fit hP hm hL in
private theorem ec83087_5791_1_12 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_19 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (@LT.lt Real Real.instLT (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
private theorem ec83087_5791_1_39 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

omit fit hP hm hL in
private theorem ec83087_5791_1_141 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_39 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_147 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false

omit fit hP hm hL in
private theorem ec83087_5791_1_151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
private theorem ec83087_5791_1_190 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec83087_5791_1_147 (nat_lit 0)

omit fit hP hm hL in
private theorem ec83087_5791_1_274 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec83087_5791_1_190 (nat_lit 1)

omit fit hP hm hL in
private theorem ec83087_5791_1_303 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec83087_5791_1_190 (nat_lit 64)

omit fit hP hm hL in
private theorem ec83087_5791_1_312 :
    ∀ (t : Int), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@abs Real Real.lattice Real.instAddGroup (ec83087_5791_1_149 t)) :=
  fun (t : Int) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.abs_rules_q842 Bool.false (ec83087_5791_1_149 t)).1

omit fit hP hm hL in
private theorem ec83087_5791_1_352 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_172) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_172 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_172 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_172 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 12) ec83087_5791_1_172

omit fit hP hm hL in
private theorem ec83087_5791_1_354 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_172) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_172 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_172 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec83087_5791_1_172 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_172 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 12) ec83087_5791_1_172

omit fit hP hm hL in
private theorem ec83087_5791_1_379 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_172), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_172 s ec83087_5791_1_172 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 12) ec83087_5791_1_172

omit fit hP hm hL in
private theorem ec83087_5791_1_391 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_172) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_172 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_172 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 12) ec83087_5791_1_172

omit fit hP hm hL in
private theorem ec83087_5791_1_419 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_172) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_172 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_172 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_172 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 12) ec83087_5791_1_172

omit fit hP hm hL in
private theorem ec83087_5791_1_422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LE.le Real Real.instLE (ec83087_5791_1_205 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_5791_1_205 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_481 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_5791_1_551 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
private theorem ec83087_5791_1_562 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_392) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_392 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 12) ec83087_5791_1_392

omit fit hP hm hL in
private theorem ec83087_5791_1_577 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 s ec83087_5791_1_336 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
private theorem ec83087_5791_1_606 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_392), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 s ec83087_5791_1_392 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 12) ec83087_5791_1_392

omit fit hP hm hL in
private theorem ec83087_5791_1_634 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_392) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_392 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 12) ec83087_5791_1_392

omit fit hP hm hL in
private theorem ec83087_5791_1_654 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_336 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
private theorem ec83087_5791_1_662 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_336 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
private theorem ec83087_5791_1_666 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_392) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 12) ec83087_5791_1_392

omit fit hP hm hL in
private theorem ec83087_5791_1_668 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_392) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec83087_5791_1_392 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 12) ec83087_5791_1_392

omit fit hP hm hL in
private theorem ec83087_5791_1_701 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec83087_5791_1_336 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
private theorem ec83087_5791_1_732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_189) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_19 p ec83087_5791_1_189 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 10))).1

omit fit hP hm hL in
private theorem ec83087_5791_1_801 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec83087_5791_1_543) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_5791_1_543 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_5791_1_543 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 20) ec83087_5791_1_543 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_5791_1_543 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 20) ec83087_5791_1_543

omit fit hP hm hL in
private theorem ec83087_5791_1_849 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec83087_5791_1_543) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_5791_1_543 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_543 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 20) ec83087_5791_1_543

omit fit hP hm hL in
private theorem ec83087_5791_1_909 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec83087_5791_1_543), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 s ec83087_5791_1_543 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 20) ec83087_5791_1_543

omit fit hP hm hL in
private theorem ec83087_5791_1_911 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec83087_5791_1_543) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 20) ec83087_5791_1_543

omit fit hP hm hL in
private theorem ec83087_5791_1_918 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec83087_5791_1_543) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_5791_1_543 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_543 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 20) ec83087_5791_1_543

omit fit hP hm hL in
private theorem ec83087_5791_1_940 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_5791_1_941 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 12) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 12) (nat_lit 2) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_5791_1_946 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_465 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec83087_5791_1_465 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)

omit fit hP hm hL in
private theorem ec83087_5791_1_949 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_5791_1_954 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 405) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_5791_1_956 :
    @LE.le Real Real.instLE ec83087_5791_1_465 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec83087_5791_1_465 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)

omit fit hP hm hL in
private theorem ec83087_5791_1_964 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  ec83087_5791_1_940.1

omit fit hP hm hL in
private theorem ec83087_5791_1_965 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_222)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_222)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_222 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_222) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_151 p ec83087_5791_1_222 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_966 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  ec83087_5791_1_954.2

omit fit hP hm hL in
private theorem ec83087_5791_1_1103 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_222)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_222 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_965 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1106 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_189)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_189 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_151 p ec83087_5791_1_189 ((by decide +kernel))).2.2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_5791_1_248 p) ec83087_5791_1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_208)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_208)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_208 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LE.le Real Real.instLE (ec83087_5791_1_205 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_208) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_422 p ec83087_5791_1_208 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_248 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_248 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_248 p) → @LE.le Real Real.instLE (ec83087_5791_1_248 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_5791_1_248 p) ec83087_5791_1_163 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_197)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_197)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LE.le Real Real.instLE (ec83087_5791_1_205 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_197) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_422 p ec83087_5791_1_197 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_248 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1183 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_197)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1184 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_208)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_208 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1182 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5791_1_1250 p))) (ec83087_5791_1_1250 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_5791_1_1250 p)).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_5791_1_1255 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1255 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1255 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_5791_1_1255 p))) (And (@LT.lt Real Real.instLT (ec83087_5791_1_1255 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec83087_5791_1_1255 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1255 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_5791_1_1255 p))) (@LE.le Real Real.instLE (ec83087_5791_1_1255 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec83087_5791_1_1255 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_5791_1_1255 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_5791_1_1255 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1255 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1312 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5791_1_1316 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5791_1_1316 p))) (ec83087_5791_1_1316 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_5791_1_1316 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5791_1_1315 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5791_1_1315 p))) (ec83087_5791_1_1315 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_5791_1_1315 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5791_1_1316 p))) (ec83087_5791_1_1316 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1330 p).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5791_1_1316 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1330 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5791_1_1315 p))) (ec83087_5791_1_1315 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1360 p).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5791_1_1315 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1360 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1387 :
    ∀ (m : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec83087_5791_1_1270 (ec83087_5791_1_144 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_1270 (ec83087_5791_1_144 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 ec83087_5791_1_1270 (ec83087_5791_1_144 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_1521 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec83087_5791_1_1271 ec83087_5791_1_169) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec83087_5791_1_169) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec83087_5791_1_169) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec83087_5791_1_1271 ec83087_5791_1_169 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

omit fit hP hm hL in
private theorem ec83087_5791_1_1546 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec83087_5791_1_1270) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec83087_5791_1_280)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_5791_1_1270 ec83087_5791_1_280 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))

omit fit hP hm hL in
private theorem ec83087_5791_1_1703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1316 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_5791_1_1316 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_5791_1_205 p) ec83087_5791_1_208 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1315 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1315 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_5791_1_1315 p)).2.1 (ec83087_5791_1_1107 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1709 :
    ∀ (m : Nat) (t : Int), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec83087_5791_1_1526 m) (ec83087_5791_1_457 t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1526 m) (ec83087_5791_1_457 t)) :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec83087_5791_1_1526 m) (ec83087_5791_1_457 t)

omit fit hP hm hL in
private theorem ec83087_5791_1_1746 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_335 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561

omit fit hP hm hL in
private theorem ec83087_5791_1_1747 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 ec83087_5791_1_335 ec83087_5791_1_1561 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561

omit fit hP hm hL in
private theorem ec83087_5791_1_1748 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561

omit fit hP hm hL in
private theorem ec83087_5791_1_1752 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_335 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561

omit fit hP hm hL in
private theorem ec83087_5791_1_1758 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1744 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1744 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_1744

omit fit hP hm hL in
private theorem ec83087_5791_1_1760 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_1744 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_1744 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_1744

omit fit hP hm hL in
private theorem ec83087_5791_1_1775 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1744 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1744 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_1744

omit fit hP hm hL in
private theorem ec83087_5791_1_1782 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_172 ec83087_5791_1_1650 ec83087_5791_1_172 ec83087_5791_1_1650 :=
  ec83087_5791_1_379 ec83087_5791_1_1650

omit fit hP hm hL in
private theorem ec83087_5791_1_1797 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_172 ec83087_5791_1_1650 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_172 ec83087_5791_1_1650) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_172 d) :=
  ec83087_5791_1_352 ec83087_5791_1_1650

omit fit hP hm hL in
private theorem ec83087_5791_1_1803 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_172 ec83087_5791_1_1650 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_172 ec83087_5791_1_1650) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_172 d) :=
  ec83087_5791_1_419 ec83087_5791_1_1650

omit fit hP hm hL in
private theorem ec83087_5791_1_1834 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_249 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677

omit fit hP hm hL in
private theorem ec83087_5791_1_1842 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 ec83087_5791_1_249 ec83087_5791_1_1677 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677

omit fit hP hm hL in
private theorem ec83087_5791_1_1844 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec83087_5791_1_187 ec83087_5791_1_1685 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec83087_5791_1_187 ec83087_5791_1_1685) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_187 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 676) ec83087_5791_1_187 ec83087_5791_1_1685

omit fit hP hm hL in
private theorem ec83087_5791_1_1848 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_249 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677

omit fit hP hm hL in
private theorem ec83087_5791_1_1849 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec83087_5791_1_187 ec83087_5791_1_1685 ec83087_5791_1_187 ec83087_5791_1_1685 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 676) ec83087_5791_1_187 ec83087_5791_1_1685

omit fit hP hm hL in
private theorem ec83087_5791_1_1850 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec83087_5791_1_187 ec83087_5791_1_1685 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec83087_5791_1_187 ec83087_5791_1_1685) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_187 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 676) ec83087_5791_1_187 ec83087_5791_1_1685

omit fit hP hm hL in
private theorem ec83087_5791_1_1853 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1614 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_1614 p) ec83087_5791_1_197)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_1614 p) ec83087_5791_1_197)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1614 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1614 p) → @LE.le Real Real.instLE (ec83087_5791_1_1614 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_1614 p) ec83087_5791_1_197) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_5791_1_1614 p) ec83087_5791_1_197 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1859 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_1841

omit fit hP hm hL in
private theorem ec83087_5791_1_1871 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1841 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_1841

omit fit hP hm hL in
private theorem ec83087_5791_1_1883 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_1614 p) ec83087_5791_1_197)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1614 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1853 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1990 :
    ∀ (m : Nat) (t : Int) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec83087_5791_1_1876 m t)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec83087_5791_1_1876 m t))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec83087_5791_1_1876 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_274 (ec83087_5791_1_1876 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_2043 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_5791_1_1992 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1992 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1992 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_5791_1_1992 p))) (And (@LT.lt Real Real.instLT (ec83087_5791_1_1992 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec83087_5791_1_1992 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1992 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_5791_1_1992 p))) (@LE.le Real Real.instLE (ec83087_5791_1_1992 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec83087_5791_1_1992 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_5791_1_1992 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2046 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_5791_1_1992 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1992 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_2043 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_2049 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1341 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_5791_1_1341 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_5791_1_141 p) (ec83087_5791_1_1378 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2064 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_638 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838

omit fit hP hm hL in
private theorem ec83087_5791_1_2068 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 ec83087_5791_1_638 ec83087_5791_1_1838 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838

omit fit hP hm hL in
private theorem ec83087_5791_1_2079 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_638 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838

omit fit hP hm hL in
private theorem ec83087_5791_1_2083 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838

omit fit hP hm hL in
private theorem ec83087_5791_1_2096 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_2066

omit fit hP hm hL in
private theorem ec83087_5791_1_2098 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_2066

omit fit hP hm hL in
private theorem ec83087_5791_1_2099 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_2066

omit fit hP hm hL in
private theorem ec83087_5791_1_2101 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_2066

omit fit hP hm hL in
private theorem ec83087_5791_1_2102 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_2066

omit fit hP hm hL in
private theorem ec83087_5791_1_2104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1355 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_248 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_5791_1_1355 p) (ec83087_5791_1_248 p) (ec83087_5791_1_12 p) (ec83087_5791_1_1376 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2105 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_426 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915

omit fit hP hm hL in
private theorem ec83087_5791_1_2110 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_366 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927

omit fit hP hm hL in
private theorem ec83087_5791_1_2117 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 ec83087_5791_1_426 ec83087_5791_1_1915 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915

omit fit hP hm hL in
private theorem ec83087_5791_1_2123 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915

omit fit hP hm hL in
private theorem ec83087_5791_1_2128 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 ec83087_5791_1_366 ec83087_5791_1_1927 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927

omit fit hP hm hL in
private theorem ec83087_5791_1_2152 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_426 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915

omit fit hP hm hL in
private theorem ec83087_5791_1_2157 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927

omit fit hP hm hL in
private theorem ec83087_5791_1_2165 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_366 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927

omit fit hP hm hL in
private theorem ec83087_5791_1_2170 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2140 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2140 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_2140

omit fit hP hm hL in
private theorem ec83087_5791_1_2172 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2140 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2140 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_2140

omit fit hP hm hL in
private theorem ec83087_5791_1_2174 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2140 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2140 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_2140

omit fit hP hm hL in
private theorem ec83087_5791_1_2175 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2109 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2109 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_2109

omit fit hP hm hL in
private theorem ec83087_5791_1_2181 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2109 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2109 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_2109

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
private theorem ec83087_5791_1_2253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) ec83087_5791_1_349 (ec83087_5791_1_2053 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_349 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_349 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2281 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2281 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2281 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2281 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2281 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2281 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2281 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2424 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_5791_1_1654) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec83087_5791_1_1654 Bool.false (nat_lit 10000000000) (nat_lit 1) ec83087_5791_1_1521

omit fit hP hm hL in
private theorem ec83087_5791_1_2506 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_280) ec83087_5791_1_795 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280)) (Nat.mul n ec83087_5791_1_795) :=
  ec83087_5791_1_2096 ec83087_5791_1_280 ec83087_5791_1_795

omit fit hP hm hL in
private theorem ec83087_5791_1_2526 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_336 d) :=
  ec83087_5791_1_654 ec83087_5791_1_2310

omit fit hP hm hL in
private theorem ec83087_5791_1_2527 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_336 d) :=
  ec83087_5791_1_662 ec83087_5791_1_2310

omit fit hP hm hL in
private theorem ec83087_5791_1_2529 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 ec83087_5791_1_336 ec83087_5791_1_2310 :=
  ec83087_5791_1_577 ec83087_5791_1_2310

omit fit hP hm hL in
private theorem ec83087_5791_1_2531 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 d t :=
  ec83087_5791_1_551 ec83087_5791_1_2310

omit fit hP hm hL in
private theorem ec83087_5791_1_2540 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2530 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2530 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_2530

omit fit hP hm hL in
private theorem ec83087_5791_1_2561 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2530 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2530 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_2530

omit fit hP hm hL in
private theorem ec83087_5791_1_2577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) ec83087_5791_1_336 (ec83087_5791_1_2380 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_577 (ec83087_5791_1_2380 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_336 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_654 (ec83087_5791_1_2380 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_336 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_662 (ec83087_5791_1_2380 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_551 (ec83087_5791_1_2380 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2599 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2599 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2599 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2599 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2599 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2599 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2627 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2425 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2425 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_392 d) :=
  fun (m : Nat) ↦ ec83087_5791_1_562 (ec83087_5791_1_2425 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2639 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2425 m) ec83087_5791_1_392 (ec83087_5791_1_2425 m) :=
  fun (m : Nat) ↦ ec83087_5791_1_606 (ec83087_5791_1_2425 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2649 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2425 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2425 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_392 d) :=
  fun (m : Nat) ↦ ec83087_5791_1_634 (ec83087_5791_1_2425 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2652 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2425 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2425 m) d t :=
  fun (m : Nat) ↦ ec83087_5791_1_666 (ec83087_5791_1_2425 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2677 :
    ∀ (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2642 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2642 m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2642 m) (Nat.add k l) (Bool.or s t) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2642 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2680 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2642 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_2642 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2882 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec83087_5791_1_1627 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec83087_5791_1_1318 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_5791_1_1627 p) (ec83087_5791_1_1318 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_5791_1_280 (ec83087_5791_1_1318 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

omit fit hP hm hL in
private theorem ec83087_5791_1_2921 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) ec83087_5791_1_554 (ec83087_5791_1_2759 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2922 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_2774 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_2774 m) d t :=
  fun (m : Nat) ↦ ec83087_5791_1_911 (ec83087_5791_1_2774 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2923 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_2774 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_2774 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_543 d) :=
  fun (m : Nat) ↦ ec83087_5791_1_918 (ec83087_5791_1_2774 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2928 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_554 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2930 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_554 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2932 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_2774 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_2774 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_543 d) :=
  fun (m : Nat) ↦ ec83087_5791_1_849 (ec83087_5791_1_2774 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2934 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2935 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_2774 m) ec83087_5791_1_543 (ec83087_5791_1_2774 m) :=
  fun (m : Nat) ↦ ec83087_5791_1_909 (ec83087_5791_1_2774 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2938 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2916 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2916 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2916 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2943 :
    ∀ (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2936 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2936 m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2936 m) (Nat.add k l) (Bool.or s t) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2936 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2944 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2936 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2936 m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2936 m) (Nat.add k l) Bool.false :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_2936 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2945 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2916 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2947 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2916 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2916 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2916 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2951 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2916 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2916 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2916 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2961 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2916 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3011 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2870 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2870 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_392 d) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_562 (ec83087_5791_1_2870 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3012 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2870 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2870 m t) d t_1 :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_666 (ec83087_5791_1_2870 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3013 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2870 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2870 m t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_392 d) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_634 (ec83087_5791_1_2870 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3015 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2870 m t) ec83087_5791_1_392 (ec83087_5791_1_2870 m t) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_606 (ec83087_5791_1_2870 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3018 :
    ∀ (m : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3010 m t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3010 m t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3010 m t) (Nat.add k l) (Bool.or s t_1) :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_3010 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3022 :
    ∀ (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3010 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_3010 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3033 :
    ∀ (m : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3010 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3010 m t) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3010 m t) (Nat.add k l) Bool.false :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_3010 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3108 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 ec83087_5791_1_243 ec83087_5791_1_1284 :=
  ec83087_5791_1_1748 ec83087_5791_1_243 ec83087_5791_1_155 ec83087_5791_1_1284 ec83087_5791_1_1747

omit fit hP hm hL in
private theorem ec83087_5791_1_3110 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2989 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2989 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_392 d) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_562 (ec83087_5791_1_2989 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3114 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_424 d) :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3115 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2989 m t) ec83087_5791_1_392 (ec83087_5791_1_2989 m t) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_606 (ec83087_5791_1_2989 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3122 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3129 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2989 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2989 m t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_392 d) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_634 (ec83087_5791_1_2989 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3130 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_424 d) :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3133 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) d t_1 :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3139 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2989 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2989 m t) d t_1 :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_666 (ec83087_5791_1_2989 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3143 :
    ∀ (m : Nat) (t : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3107 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3107 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_3107 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3149 :
    ∀ (m : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3134 m t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3134 m t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3134 m t) (Nat.add k l) (Bool.or s t_1) :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_3134 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3151 :
    ∀ (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3134 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_3134 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3222 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_172 ec83087_5791_1_1650 ec83087_5791_1_72 ec83087_5791_1_786 :=
  ec83087_5791_1_391 ec83087_5791_1_1650 ec83087_5791_1_72 ec83087_5791_1_1270 ec83087_5791_1_786 ec83087_5791_1_1782

omit fit hP hm hL in
private theorem ec83087_5791_1_3305 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec83087_5791_1_187 ec83087_5791_1_1685 ec83087_5791_1_122 ec83087_5791_1_762 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 676) ec83087_5791_1_187 ec83087_5791_1_1685 ec83087_5791_1_122 ec83087_5791_1_1289 ec83087_5791_1_762 ec83087_5791_1_1849

omit fit hP hm hL in
private theorem ec83087_5791_1_3310 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 ec83087_5791_1_60 ec83087_5791_1_766 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 ec83087_5791_1_60 ec83087_5791_1_1289 ec83087_5791_1_766 ec83087_5791_1_1842

omit fit hP hm hL in
private theorem ec83087_5791_1_3351 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_3203 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_3203 m t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_543 d) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_849 (ec83087_5791_1_3203 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3352 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_3203 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_3203 m t) d t_1 :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_911 (ec83087_5791_1_3203 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3353 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_3203 m t) ec83087_5791_1_543 (ec83087_5791_1_3203 m t) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_909 (ec83087_5791_1_3203 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3354 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_3203 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_3203 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_543 d) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_918 (ec83087_5791_1_3203 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3360 :
    ∀ (m : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3356 m t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3356 m t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3356 m t) (Nat.add k l) (Bool.or s t_1) :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_3356 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3366 :
    ∀ (m : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3356 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3356 m t) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3356 m t) (Nat.add k l) Bool.false :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_3356 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3697 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 ec83087_5791_1_404 ec83087_5791_1_1545 :=
  ec83087_5791_1_2083 ec83087_5791_1_404 ec83087_5791_1_155 ec83087_5791_1_1545 ec83087_5791_1_2068

omit fit hP hm hL in
private theorem ec83087_5791_1_3700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1627 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1318 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec83087_5791_1_1627 p) (ec83087_5791_1_1318 p) (ec83087_5791_1_2882 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3764 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 ec83087_5791_1_188 ec83087_5791_1_1660 :=
  ec83087_5791_1_2157 ec83087_5791_1_188 ec83087_5791_1_146 ec83087_5791_1_1660 ec83087_5791_1_2128

omit fit hP hm hL in
private theorem ec83087_5791_1_3774 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 ec83087_5791_1_210 ec83087_5791_1_1675 :=
  ec83087_5791_1_2123 ec83087_5791_1_210 ec83087_5791_1_153 ec83087_5791_1_1675 ec83087_5791_1_2117

omit fit hP hm hL in
private theorem ec83087_5791_1_3807 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 ec83087_5791_1_84 ec83087_5791_1_812 :=
  ec83087_5791_1_1748 ec83087_5791_1_84 ec83087_5791_1_153 ec83087_5791_1_812 ec83087_5791_1_3108

omit fit hP hm hL in
private theorem ec83087_5791_1_3810 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 ec83087_5791_1_14 ec83087_5791_1_903 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 ec83087_5791_1_14 ec83087_5791_1_1654 ec83087_5791_1_903 ec83087_5791_1_2198

omit fit hP hm hL in
private theorem ec83087_5791_1_3875 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) ec83087_5791_1_251 (ec83087_5791_1_1750 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2271 p ec83087_5791_1_251 (ec83087_5791_1_410 p) (ec83087_5791_1_1750 p) (ec83087_5791_1_2253 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4014 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 ec83087_5791_1_207 ec83087_5791_1_1280 :=
  ec83087_5791_1_2531 ec83087_5791_1_207 ec83087_5791_1_1693 ec83087_5791_1_1280 ec83087_5791_1_2529

omit fit hP hm hL in
private theorem ec83087_5791_1_4042 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) ec83087_5791_1_207 (ec83087_5791_1_1327 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2596 p ec83087_5791_1_207 ec83087_5791_1_1693 (ec83087_5791_1_1327 p) (ec83087_5791_1_2577 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4069 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2425 m) ec83087_5791_1_172 (ec83087_5791_1_2193 m) :=
  fun (m : Nat) ↦ ec83087_5791_1_2652 m ec83087_5791_1_172 (ec83087_5791_1_144 m) (ec83087_5791_1_2193 m) (ec83087_5791_1_2639 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_4111 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 ec83087_5791_1_195 ec83087_5791_1_1281 :=
  ec83087_5791_1_2083 ec83087_5791_1_195 ec83087_5791_1_146 ec83087_5791_1_1281 ec83087_5791_1_3697

omit fit hP hm hL in
private theorem ec83087_5791_1_4186 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 ec83087_5791_1_80 ec83087_5791_1_862 :=
  ec83087_5791_1_2157 ec83087_5791_1_80 ec83087_5791_1_1289 ec83087_5791_1_862 ec83087_5791_1_3764

omit fit hP hm hL in
private theorem ec83087_5791_1_4187 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 ec83087_5791_1_111 ec83087_5791_1_744 :=
  ec83087_5791_1_2123 ec83087_5791_1_111 ec83087_5791_1_1289 ec83087_5791_1_744 ec83087_5791_1_3774

omit fit hP hm hL in
private theorem ec83087_5791_1_4268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) ec83087_5791_1_388 (ec83087_5791_1_2063 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2934 p ec83087_5791_1_388 ec83087_5791_1_1289 (ec83087_5791_1_2063 p) (ec83087_5791_1_2921 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4270 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_2774 m) ec83087_5791_1_417 (ec83087_5791_1_2484 m) :=
  fun (m : Nat) ↦ ec83087_5791_1_2922 m ec83087_5791_1_417 (ec83087_5791_1_144 m) (ec83087_5791_1_2484 m) (ec83087_5791_1_2935 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_4290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) ec83087_5791_1_17 ec83087_5791_1_774 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2271 p ec83087_5791_1_17 (ec83087_5791_1_1379 p) ec83087_5791_1_774 (ec83087_5791_1_3875 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4329 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2870 m t) ec83087_5791_1_172 ec83087_5791_1_1728 :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3012 m t ec83087_5791_1_172 (ec83087_5791_1_1889 m t) ec83087_5791_1_1728 (ec83087_5791_1_3015 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4337 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 ec83087_5791_1_1 ec83087_5791_1_798 :=
  ec83087_5791_1_2531 ec83087_5791_1_1 ec83087_5791_1_156 ec83087_5791_1_798 ec83087_5791_1_4014

omit fit hP hm hL in
private theorem ec83087_5791_1_4353 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 ec83087_5791_1_126 ec83087_5791_1_898 :=
  ec83087_5791_1_2083 ec83087_5791_1_126 ec83087_5791_1_156 ec83087_5791_1_898 ec83087_5791_1_4111

omit fit hP hm hL in
private theorem ec83087_5791_1_4365 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2989 m t) ec83087_5791_1_172 (ec83087_5791_1_2753 m t) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3139 m t ec83087_5791_1_172 (ec83087_5791_1_457 t) (ec83087_5791_1_2753 m t) (ec83087_5791_1_3115 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4367 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) ec83087_5791_1_241 (ec83087_5791_1_2767 m t) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3133 m t ec83087_5791_1_241 (ec83087_5791_1_457 t) (ec83087_5791_1_2767 m t) (ec83087_5791_1_3122 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) ec83087_5791_1_1 ec83087_5791_1_798 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2596 p ec83087_5791_1_1 (ec83087_5791_1_410 p) ec83087_5791_1_798 (ec83087_5791_1_4042 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4441 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2425 m) ec83087_5791_1_72 ec83087_5791_1_1386 :=
  fun (m : Nat) ↦ ec83087_5791_1_2652 m ec83087_5791_1_72 (ec83087_5791_1_1526 m) ec83087_5791_1_1386 (ec83087_5791_1_4069 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_4448 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_3203 m t) ec83087_5791_1_417 (ec83087_5791_1_2969 m t) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3352 m t ec83087_5791_1_417 (ec83087_5791_1_457 t) (ec83087_5791_1_2969 m t) (ec83087_5791_1_3353 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_638 (nat_lit 1)) :=
  ec83087_5791_1_2064 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec83087_5791_1_4353

omit fit hP hm hL in
private theorem ec83087_5791_1_4551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) ec83087_5791_1_170 ec83087_5791_1_1385 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2934 p ec83087_5791_1_170 (ec83087_5791_1_1379 p) ec83087_5791_1_1385 (ec83087_5791_1_4268 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4573 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2870 m t) ec83087_5791_1_72 ec83087_5791_1_1016 :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3012 m t ec83087_5791_1_72 ec83087_5791_1_1289 ec83087_5791_1_1016 (ec83087_5791_1_4329 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4582 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_2774 m) ec83087_5791_1_212 ec83087_5791_1_1633 :=
  fun (m : Nat) ↦ ec83087_5791_1_2922 m ec83087_5791_1_212 (ec83087_5791_1_1526 m) ec83087_5791_1_1633 (ec83087_5791_1_4270 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_4637 :
    ∀ (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t)) (ec83087_5791_1_1876 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_424 ec83087_5791_1_103) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3114 m t ec83087_5791_1_103 (ec83087_5791_1_1876 m t) (ec83087_5791_1_1632 m) (ec83087_5791_1_4367 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4638 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) ec83087_5791_1_103 (ec83087_5791_1_1632 m) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3133 m t ec83087_5791_1_103 (ec83087_5791_1_1876 m t) (ec83087_5791_1_1632 m) (ec83087_5791_1_4367 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4639 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2989 m t) ec83087_5791_1_72 (ec83087_5791_1_1615 m) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3139 m t ec83087_5791_1_72 (ec83087_5791_1_1876 m t) (ec83087_5791_1_1615 m) (ec83087_5791_1_4365 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6338253001141147008514342539257448800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6338253001141147008514342539257448800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6338253001141147008514342539257448800) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1506 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6338253001141147008514342539257448800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6338253001141147008514342539257448800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6338253001141147008514342539257448800) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1506 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6338253001141147008514342539257448800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6338253001141147008514342539257448800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6338253001141147008514342539257448800) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) d t_1 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_4658 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4660 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_4658 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4662 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_4658 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_4658 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_4658 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4665 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_4658 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5791_1_4658 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_4658 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) ec83087_5791_1_136 ec83087_5791_1_860 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2934 p ec83087_5791_1_136 ec83087_5791_1_465 ec83087_5791_1_860 (ec83087_5791_1_4551 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4697 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_2774 m) ec83087_5791_1_85 ec83087_5791_1_897 :=
  fun (m : Nat) ↦ ec83087_5791_1_2922 m ec83087_5791_1_85 ec83087_5791_1_1270 ec83087_5791_1_897 (ec83087_5791_1_4582 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_4698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) ec83087_5791_1_280 ec83087_5791_1_1540 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280) (Nat.mul n ec83087_5791_1_1540) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4659 p m t ec83087_5791_1_280 ec83087_5791_1_1540

omit fit hP hm hL in
private theorem ec83087_5791_1_4718 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_3203 m t) ec83087_5791_1_212 (ec83087_5791_1_1885 m) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3352 m t ec83087_5791_1_212 (ec83087_5791_1_1876 m t) (ec83087_5791_1_1885 m) (ec83087_5791_1_4448 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4744 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_554 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2930 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec83087_5791_1_4679 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4822 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_3203 m t) ec83087_5791_1_85 ec83087_5791_1_897 :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3352 m t ec83087_5791_1_85 (ec83087_5791_1_1526 m) ec83087_5791_1_897 (ec83087_5791_1_4718 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4927 :
    @LT.lt Real Real.instLT ec83087_5791_1_1324 ec83087_5791_1_461 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 (Nat.add ec83087_5791_1_875 ec83087_5791_1_690) ec83087_5791_1_1324 ec83087_5791_1_461 (Nat.mul (nat_lit 10) ec83087_5791_1_618) (Nat.mul (nat_lit 7) ec83087_5791_1_414) (ec83087_5791_1_1871 ec83087_5791_1_1289 ec83087_5791_1_618 (nat_lit 10) (ec83087_5791_1_1848 ec83087_5791_1_60 ec83087_5791_1_1289 ec83087_5791_1_766 ec83087_5791_1_1842)) (ec83087_5791_1_1859 ec83087_5791_1_280 ec83087_5791_1_414 (nat_lit 7) (ec83087_5791_1_1834 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec83087_5791_1_3310)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_1841 ec83087_5791_1_1359 ec83087_5791_1_518 ec83087_5791_1_875 ec83087_5791_1_690 (ec83087_5791_1_1859 ec83087_5791_1_1289 ec83087_5791_1_545 (nat_lit 100) (ec83087_5791_1_1834 ec83087_5791_1_60 ec83087_5791_1_1289 ec83087_5791_1_766 ec83087_5791_1_1842)) (ec83087_5791_1_1871 ec83087_5791_1_280 ec83087_5791_1_397 (nat_lit 70) (ec83087_5791_1_1848 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec83087_5791_1_3310)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2)

omit fit hP hm hL in
private theorem ec83087_5791_1_4989 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1289 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 676) ec83087_5791_1_187 ec83087_5791_1_1685 (Nat.add ec83087_5791_1_962 ec83087_5791_1_1294) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1289 (nat_lit 0) (ec83087_5791_1_296 ec83087_5791_1_122) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_5791_1_1852) (ec83087_5791_1_1844 ec83087_5791_1_122 ec83087_5791_1_1289 ec83087_5791_1_762 ec83087_5791_1_1849) (nat_lit 99) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_1852 ec83087_5791_1_962 ec83087_5791_1_1294 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_1852 ec83087_5791_1_550 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec83087_5791_1_1852 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 (nat_lit 0) ec83087_5791_1_377 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_5791_1_1852) (ec83087_5791_1_1850 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec83087_5791_1_3305) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_1852 ec83087_5791_1_511 ec83087_5791_1_1359 ec83087_5791_1_628 ec83087_5791_1_759 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_1852 ec83087_5791_1_280 ec83087_5791_1_318 (nat_lit 69) (ec83087_5791_1_1844 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec83087_5791_1_3305)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_1852 ec83087_5791_1_1289 ec83087_5791_1_565 (nat_lit 100) (ec83087_5791_1_1850 ec83087_5791_1_122 ec83087_5791_1_1289 ec83087_5791_1_762 ec83087_5791_1_1849)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1))

omit fit hP hm hL in
private theorem ec83087_5791_1_5126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t)) (ec83087_5791_1_1250 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1506 ec83087_5791_1_1450) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4655 p m t ec83087_5791_1_1450 (ec83087_5791_1_1250 p) (ec83087_5791_1_4594 p m t) (ec83087_5791_1_4657 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5127 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) ec83087_5791_1_1450 (ec83087_5791_1_4594 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4656 p m t ec83087_5791_1_1450 (ec83087_5791_1_1250 p) (ec83087_5791_1_4594 p m t) (ec83087_5791_1_4657 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5130 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1654 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 (Nat.add ec83087_5791_1_943 ec83087_5791_1_1257) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1654 (nat_lit 0) (ec83087_5791_1_306 ec83087_5791_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_5791_1_2211) (ec83087_5791_1_2206 ec83087_5791_1_14 ec83087_5791_1_1654 ec83087_5791_1_903 ec83087_5791_1_2198) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_2211 ec83087_5791_1_943 ec83087_5791_1_1257 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_2211 ec83087_5791_1_620 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_2211 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 (nat_lit 0) ec83087_5791_1_357 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_5791_1_2211) (ec83087_5791_1_2190 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_5791_1_3810) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_2211 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec83087_5791_1_280) ec83087_5791_1_1654 ec83087_5791_1_629 ec83087_5791_1_697 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_2211 ec83087_5791_1_280 ec83087_5791_1_340 (nat_lit 10000000000) (ec83087_5791_1_2206 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_5791_1_3810)) (ec83087_5791_1_2190 ec83087_5791_1_14 ec83087_5791_1_1654 ec83087_5791_1_903 ec83087_5791_1_2198) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_5791_1_1654 ec83087_5791_1_280 Bool.false (nat_lit 10000000000) (nat_lit 0) ec83087_5791_1_1521)))

omit fit hP hm hL in
private theorem ec83087_5791_1_5138 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_5791_1_1654) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec83087_5791_1_1654 (ec83087_5791_1_205 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec83087_5791_1_5130

omit fit hP hm hL in
private theorem ec83087_5791_1_5139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_205 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1654 (ec83087_5791_1_205 p) ec83087_5791_1_5130 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_5186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2331 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) d t_1 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec83087_5791_1_5187 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_5187 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_5187 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5791_1_5187 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_5791_1_5187 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_5187 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5197 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_5187 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_5187 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5199 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_5791_1_5187 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_5187 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_5187 p m ν t)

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
private theorem ec83087_5791_1_5208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec83087_5791_1_5204 p m ν t)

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
private theorem ec83087_5791_1_5220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_280 ec83087_5791_1_2362 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280) (Nat.mul n ec83087_5791_1_2362) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5201 p m ν t ec83087_5791_1_280 ec83087_5791_1_2362

omit fit hP hm hL in
private theorem ec83087_5791_1_5224 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_1289 ec83087_5791_1_2414 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_1289) (Nat.mul n ec83087_5791_1_2414) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5201 p m ν t ec83087_5791_1_1289 ec83087_5791_1_2414

omit fit hP hm hL in
private theorem ec83087_5791_1_5225 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_280 ec83087_5791_1_2374 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280) (Nat.mul n ec83087_5791_1_2374) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5210 p m ν t ec83087_5791_1_280 ec83087_5791_1_2374

omit fit hP hm hL in
private theorem ec83087_5791_1_5226 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (ec83087_5791_1_157 p) ec83087_5791_1_3096 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec83087_5791_1_157 p)) (Nat.mul n ec83087_5791_1_3096) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5201 p m ν t (ec83087_5791_1_157 p) ec83087_5791_1_3096

omit fit hP hm hL in
private theorem ec83087_5791_1_5228 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_1289 ec83087_5791_1_2479 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_1289) (Nat.mul n ec83087_5791_1_2479) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5210 p m ν t ec83087_5791_1_1289 ec83087_5791_1_2479

omit fit hP hm hL in
private theorem ec83087_5791_1_5298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) ec83087_5791_1_1428 (ec83087_5791_1_4512 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4656 p m t ec83087_5791_1_1428 (ec83087_5791_1_1319 p) (ec83087_5791_1_4512 p m t) (ec83087_5791_1_5127 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) d t_1 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5791_1_5310 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec83087_5791_1_5310 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_5310 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_5310 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_5310 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_5310 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_5310 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_5791_1_5310 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_5310 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_5791_1_5310 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5325 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_280 ec83087_5791_1_2665 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280) (Nat.mul n ec83087_5791_1_2665) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5316 p m ν t ec83087_5791_1_280 ec83087_5791_1_2665

omit fit hP hm hL in
private theorem ec83087_5791_1_5327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_1289 ec83087_5791_1_2775 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_1289) (Nat.mul n ec83087_5791_1_2775) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5316 p m ν t ec83087_5791_1_1289 ec83087_5791_1_2775

omit fit hP hm hL in
private theorem ec83087_5791_1_5338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) ec83087_5791_1_1374 (ec83087_5791_1_4461 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4656 p m t ec83087_5791_1_1374 (ec83087_5791_1_724 t) (ec83087_5791_1_4461 p m t) (ec83087_5791_1_5298 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) ec83087_5791_1_1298 (ec83087_5791_1_4331 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4656 p m t ec83087_5791_1_1298 (ec83087_5791_1_1889 m t) (ec83087_5791_1_4331 p) (ec83087_5791_1_5338 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5357 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1526 m) :=
  fun (m : Nat) ↦ ec83087_5791_1_668 (ec83087_5791_1_2425 m) ec83087_5791_1_2287 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1526 m) (nat_lit 0) ec83087_5791_1_937 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_5791_1_2642 m)) (ec83087_5791_1_2627 m ec83087_5791_1_72 (ec83087_5791_1_1526 m) ec83087_5791_1_1386 (ec83087_5791_1_4069 m)) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_2677 m ec83087_5791_1_781 ec83087_5791_1_2005 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2642 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1270 (nat_lit 0) ec83087_5791_1_603 (ec83087_5791_1_2680 m) (ec83087_5791_1_2649 m (nat_lit 1) ec83087_5791_1_1270 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_5791_1_4441 m)) (ec83087_5791_1_354 ec83087_5791_1_1650 ec83087_5791_1_1577 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1270 (nat_lit 0) ec83087_5791_1_613 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_5791_1_1789) (ec83087_5791_1_1803 ec83087_5791_1_72 ec83087_5791_1_1270 ec83087_5791_1_786 ec83087_5791_1_1782) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_1789 ec83087_5791_1_945 ec83087_5791_1_1277 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_1789 ec83087_5791_1_589 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_1789 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 (nat_lit 0) ec83087_5791_1_320 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_5791_1_1789) (ec83087_5791_1_1797 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec83087_5791_1_3222) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_1789 ec83087_5791_1_453 ec83087_5791_1_1270 ec83087_5791_1_695 ec83087_5791_1_647 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_1789 ec83087_5791_1_280 ec83087_5791_1_330 (nat_lit 2) (ec83087_5791_1_1803 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec83087_5791_1_3222)) (ec83087_5791_1_1797 ec83087_5791_1_72 ec83087_5791_1_1270 ec83087_5791_1_786 ec83087_5791_1_1782) ec83087_5791_1_1546)))) (ec83087_5791_1_2677 m ec83087_5791_1_1181 ec83087_5791_1_1648 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_2642 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_144 m) (nat_lit 0) ec83087_5791_1_1000 (ec83087_5791_1_2680 m) (ec83087_5791_1_2649 m ec83087_5791_1_172 (ec83087_5791_1_144 m) (ec83087_5791_1_2193 m) (ec83087_5791_1_2639 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 m).1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_2642 m) (ec83087_5791_1_1380 m) (ec83087_5791_1_1526 m) ec83087_5791_1_1361 ec83087_5791_1_797 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_5791_1_2642 m) ec83087_5791_1_1270 (ec83087_5791_1_144 m) ec83087_5791_1_609 ec83087_5791_1_1024 (ec83087_5791_1_2627 m (nat_lit 1) ec83087_5791_1_1270 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_5791_1_4441 m)) (ec83087_5791_1_2627 m ec83087_5791_1_172 (ec83087_5791_1_144 m) (ec83087_5791_1_2193 m) (ec83087_5791_1_2639 m))) (ec83087_5791_1_2649 m ec83087_5791_1_72 (ec83087_5791_1_1526 m) ec83087_5791_1_1386 (ec83087_5791_1_4069 m)) (ec83087_5791_1_1387 m))))

omit fit hP hm hL in
private theorem ec83087_5791_1_5360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) ec83087_5791_1_1258 (ec83087_5791_1_4214 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4656 p m t ec83087_5791_1_1258 (ec83087_5791_1_1305 p) (ec83087_5791_1_4214 p) (ec83087_5791_1_5356 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) ec83087_5791_1_1222 (ec83087_5791_1_4100 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4656 p m t ec83087_5791_1_1222 (ec83087_5791_1_157 p) (ec83087_5791_1_4100 p) (ec83087_5791_1_5360 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_2266 (ec83087_5791_1_5172 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_2266 (ec83087_5791_1_1308 p) (ec83087_5791_1_5172 p m ν t) (ec83087_5791_1_5188 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_2267 (ec83087_5791_1_5175 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_2267 (ec83087_5791_1_1308 p) (ec83087_5791_1_5175 p m ν t) (ec83087_5791_1_5202 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) ec83087_5791_1_1171 (ec83087_5791_1_4007 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4656 p m t ec83087_5791_1_1171 (ec83087_5791_1_363 p) (ec83087_5791_1_4007 p) (ec83087_5791_1_5367 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) ec83087_5791_1_1031 (ec83087_5791_1_3827 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4656 p m t ec83087_5791_1_1031 (ec83087_5791_1_1381 p) (ec83087_5791_1_3827 p) (ec83087_5791_1_5375 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2546 (ec83087_5791_1_5268 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2546 (ec83087_5791_1_1308 p) (ec83087_5791_1_5268 p m ν t) (ec83087_5791_1_5312 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) ec83087_5791_1_827 (ec83087_5791_1_3498 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4656 p m t ec83087_5791_1_827 (ec83087_5791_1_1315 p) (ec83087_5791_1_3498 p) (ec83087_5791_1_5381 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) ec83087_5791_1_615 (ec83087_5791_1_2991 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4656 p m t ec83087_5791_1_615 (ec83087_5791_1_1417 p) (ec83087_5791_1_2991 p) (ec83087_5791_1_5383 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5389 :
    ∀ (m : Nat) (t : Int), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1876 m t) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_668 (ec83087_5791_1_2989 m t) ec83087_5791_1_2287 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1876 m t) (nat_lit 0) ec83087_5791_1_937 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_5791_1_3134 m t)) (ec83087_5791_1_3110 m t ec83087_5791_1_72 (ec83087_5791_1_1876 m t) (ec83087_5791_1_1615 m) (ec83087_5791_1_4365 m t)) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_3149 m t ec83087_5791_1_781 ec83087_5791_1_2005 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_3134 m t) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1526 m) (nat_lit 0) ec83087_5791_1_603 (ec83087_5791_1_3151 m t) (ec83087_5791_1_3129 m t (nat_lit 1) (ec83087_5791_1_1526 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_5791_1_4639 m t)) (ec83087_5791_1_5357 m)) (ec83087_5791_1_3149 m t ec83087_5791_1_1181 ec83087_5791_1_1648 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_3134 m t) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_457 t) (nat_lit 0) ec83087_5791_1_1000 (ec83087_5791_1_3151 m t) (ec83087_5791_1_3129 m t ec83087_5791_1_172 (ec83087_5791_1_457 t) (ec83087_5791_1_2753 m t) (ec83087_5791_1_3115 m t)) (ec83087_5791_1_312 t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_3134 m t) (ec83087_5791_1_1727 m t) (ec83087_5791_1_1876 m t) ec83087_5791_1_1361 ec83087_5791_1_797 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_5791_1_3134 m t) (ec83087_5791_1_1526 m) (ec83087_5791_1_457 t) ec83087_5791_1_609 ec83087_5791_1_1024 (ec83087_5791_1_3110 m t (nat_lit 1) (ec83087_5791_1_1526 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_5791_1_4639 m t)) (ec83087_5791_1_3110 m t ec83087_5791_1_172 (ec83087_5791_1_457 t) (ec83087_5791_1_2753 m t) (ec83087_5791_1_3115 m t))) (ec83087_5791_1_3129 m t ec83087_5791_1_72 (ec83087_5791_1_1876 m t) (ec83087_5791_1_1615 m) (ec83087_5791_1_4365 m t)) (ec83087_5791_1_1709 m t))))

omit fit hP hm hL in
private theorem ec83087_5791_1_5391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) ec83087_5791_1_399 (ec83087_5791_1_2426 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4656 p m t ec83087_5791_1_399 ec83087_5791_1_1289 (ec83087_5791_1_2426 p) (ec83087_5791_1_5388 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_2240 (ec83087_5791_1_5160 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_2240 (ec83087_5791_1_1601 p) (ec83087_5791_1_5160 p m ν t) (ec83087_5791_1_5368 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1601 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2331 ec83087_5791_1_2240) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5186 p m ν t ec83087_5791_1_2240 (ec83087_5791_1_1601 p) (ec83087_5791_1_5160 p m ν t) (ec83087_5791_1_5368 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5398 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 (Nat.add ec83087_5791_1_1607 ec83087_5791_1_2830) (Bool.or Bool.true Bool.true) :=
  ec83087_5791_1_2102 ec83087_5791_1_1607 ec83087_5791_1_2830 Bool.true Bool.true (ec83087_5791_1_2098 ec83087_5791_1_1541 Bool.true (nat_lit 12799) (ec83087_5791_1_2099 ec83087_5791_1_511 ec83087_5791_1_276 ec83087_5791_1_1032 ec83087_5791_1_1213 (ec83087_5791_1_2506 (nat_lit 69) ec83087_5791_1_4466) (ec83087_5791_1_2101 ec83087_5791_1_146 ec83087_5791_1_1160 (nat_lit 100) (ec83087_5791_1_2079 ec83087_5791_1_195 ec83087_5791_1_146 ec83087_5791_1_1281 ec83087_5791_1_3697)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 (Nat.add ec83087_5791_1_1408 ec83087_5791_1_1492) ec83087_5791_1_511 ec83087_5791_1_276 (Nat.mul (nat_lit 69) ec83087_5791_1_537) (Nat.mul (nat_lit 100) ec83087_5791_1_1004) (ec83087_5791_1_2181 ec83087_5791_1_280 ec83087_5791_1_537 (nat_lit 69) (ec83087_5791_1_2110 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec83087_5791_1_4186)) (ec83087_5791_1_2175 ec83087_5791_1_146 ec83087_5791_1_1004 (nat_lit 100) (ec83087_5791_1_2165 ec83087_5791_1_188 ec83087_5791_1_146 ec83087_5791_1_1660 ec83087_5791_1_2128)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_2109 ec83087_5791_1_1408 ec83087_5791_1_1492 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_2109 ec83087_5791_1_511 ec83087_5791_1_1359 ec83087_5791_1_791 ec83087_5791_1_1045 (ec83087_5791_1_2175 ec83087_5791_1_280 ec83087_5791_1_678 (nat_lit 69) (ec83087_5791_1_2165 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec83087_5791_1_4186)) (ec83087_5791_1_2181 ec83087_5791_1_1289 ec83087_5791_1_907 (nat_lit 100) (ec83087_5791_1_2110 ec83087_5791_1_80 ec83087_5791_1_1289 ec83087_5791_1_862 ec83087_5791_1_3764)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_2109 ec83087_5791_1_1390 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_2109 ec83087_5791_1_1289 ec83087_5791_1_146 ec83087_5791_1_916 ec83087_5791_1_1056 (ec83087_5791_1_2165 ec83087_5791_1_80 ec83087_5791_1_1289 ec83087_5791_1_862 ec83087_5791_1_3764) (ec83087_5791_1_2110 ec83087_5791_1_188 ec83087_5791_1_146 ec83087_5791_1_1660 ec83087_5791_1_2128) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec83087_5791_1_2102 ec83087_5791_1_1651 ec83087_5791_1_2012 Bool.true Bool.false (ec83087_5791_1_2098 ec83087_5791_1_1598 Bool.true (nat_lit 99) (ec83087_5791_1_2099 ec83087_5791_1_430 ec83087_5791_1_278 ec83087_5791_1_992 ec83087_5791_1_1247 (ec83087_5791_1_2506 (nat_lit 20493) ec83087_5791_1_4466) (ec83087_5791_1_2101 ec83087_5791_1_155 ec83087_5791_1_1230 (nat_lit 1280) (ec83087_5791_1_2079 ec83087_5791_1_404 ec83087_5791_1_155 ec83087_5791_1_1545 ec83087_5791_1_2068)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 (Nat.add ec83087_5791_1_1495 ec83087_5791_1_1530) ec83087_5791_1_430 ec83087_5791_1_278 (Nat.mul (nat_lit 20493) ec83087_5791_1_631) (Nat.mul (nat_lit 1280) ec83087_5791_1_979) (ec83087_5791_1_1758 ec83087_5791_1_280 ec83087_5791_1_631 (nat_lit 20493) (ec83087_5791_1_1746 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec83087_5791_1_3807)) (ec83087_5791_1_1775 ec83087_5791_1_155 ec83087_5791_1_979 (nat_lit 1280) (ec83087_5791_1_1752 ec83087_5791_1_243 ec83087_5791_1_155 ec83087_5791_1_1284 ec83087_5791_1_1747)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_1744 ec83087_5791_1_1495 ec83087_5791_1_1530 Bool.true Bool.false (ec83087_5791_1_1760 ec83087_5791_1_1403 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_1744 ec83087_5791_1_430 ec83087_5791_1_258 ec83087_5791_1_874 ec83087_5791_1_1087 (ec83087_5791_1_1775 ec83087_5791_1_280 ec83087_5791_1_676 (nat_lit 20493) (ec83087_5791_1_1752 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec83087_5791_1_3807)) (ec83087_5791_1_1758 ec83087_5791_1_153 ec83087_5791_1_787 (nat_lit 12800) (ec83087_5791_1_1746 ec83087_5791_1_84 ec83087_5791_1_153 ec83087_5791_1_812 ec83087_5791_1_3108)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 (Nat.add ec83087_5791_1_1490 ec83087_5791_1_1575) ec83087_5791_1_430 ec83087_5791_1_258 (Nat.mul (nat_lit 20493) ec83087_5791_1_588) (Nat.mul (nat_lit 12800) ec83087_5791_1_971) (ec83087_5791_1_2170 ec83087_5791_1_280 ec83087_5791_1_588 (nat_lit 20493) (ec83087_5791_1_2105 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec83087_5791_1_4187)) (ec83087_5791_1_2172 ec83087_5791_1_153 ec83087_5791_1_971 (nat_lit 12800) (ec83087_5791_1_2152 ec83087_5791_1_210 ec83087_5791_1_153 ec83087_5791_1_1675 ec83087_5791_1_2117)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_2140 ec83087_5791_1_1490 ec83087_5791_1_1575 Bool.true Bool.false (ec83087_5791_1_2174 ec83087_5791_1_1429 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_2140 ec83087_5791_1_511 ec83087_5791_1_1359 ec83087_5791_1_789 ec83087_5791_1_978 (ec83087_5791_1_2172 ec83087_5791_1_280 ec83087_5791_1_643 (nat_lit 69) (ec83087_5791_1_2152 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec83087_5791_1_4187)) (ec83087_5791_1_2170 ec83087_5791_1_1289 ec83087_5791_1_857 (nat_lit 100) (ec83087_5791_1_2105 ec83087_5791_1_111 ec83087_5791_1_1289 ec83087_5791_1_744 ec83087_5791_1_3774)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec83087_5791_1_2174 ec83087_5791_1_1509 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec83087_5791_1_2140 ec83087_5791_1_1339 ec83087_5791_1_256 ec83087_5791_1_1007 ec83087_5791_1_1176 (ec83087_5791_1_2172 ec83087_5791_1_1289 ec83087_5791_1_831 (nat_lit 594) (ec83087_5791_1_2152 ec83087_5791_1_111 ec83087_5791_1_1289 ec83087_5791_1_744 ec83087_5791_1_3774)) (ec83087_5791_1_2170 ec83087_5791_1_153 ec83087_5791_1_1096 (nat_lit 256) (ec83087_5791_1_2105 ec83087_5791_1_210 ec83087_5791_1_153 ec83087_5791_1_1675 ec83087_5791_1_2117)) ec83087_5791_1_964)))))) (ec83087_5791_1_1760 ec83087_5791_1_1461 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_1744 ec83087_5791_1_259 ec83087_5791_1_155 ec83087_5791_1_1088 ec83087_5791_1_1059 (ec83087_5791_1_1775 ec83087_5791_1_153 ec83087_5791_1_825 (nat_lit 10) (ec83087_5791_1_1752 ec83087_5791_1_84 ec83087_5791_1_153 ec83087_5791_1_812 ec83087_5791_1_3108)) (ec83087_5791_1_1746 ec83087_5791_1_243 ec83087_5791_1_155 ec83087_5791_1_1284 ec83087_5791_1_1747) ec83087_5791_1_481)))))) (ec83087_5791_1_2098 ec83087_5791_1_1934 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_2066 ec83087_5791_1_886 ec83087_5791_1_156 ec83087_5791_1_1621 ec83087_5791_1_1008 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec83087_5791_1_2066 ec83087_5791_1_279 ec83087_5791_1_155 ec83087_5791_1_1205 ec83087_5791_1_1206 (ec83087_5791_1_2096 ec83087_5791_1_146 ec83087_5791_1_1130 (nat_lit 10) (ec83087_5791_1_2064 ec83087_5791_1_195 ec83087_5791_1_146 ec83087_5791_1_1281 ec83087_5791_1_3697)) (ec83087_5791_1_2064 ec83087_5791_1_404 ec83087_5791_1_155 ec83087_5791_1_1545 ec83087_5791_1_2068)) (ec83087_5791_1_2079 ec83087_5791_1_126 ec83087_5791_1_156 ec83087_5791_1_898 ec83087_5791_1_4111) ec83087_5791_1_949)))

omit fit hP hm hL in
private theorem ec83087_5791_1_5399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec83087_5791_1_1289) (Nat.mul (nat_lit 1) ec83087_5791_1_1678) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4659 p m t ec83087_5791_1_1289 ec83087_5791_1_1678 (nat_lit 1) (ec83087_5791_1_4655 p m t ec83087_5791_1_399 ec83087_5791_1_1289 (ec83087_5791_1_2426 p) (ec83087_5791_1_5388 p m t))

omit fit hP hm hL in
private theorem ec83087_5791_1_5400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_5791_1_1289)) (Nat.mul (nat_lit 100) ec83087_5791_1_1681) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4660 p m t ec83087_5791_1_1289 ec83087_5791_1_1681 (nat_lit 100) (ec83087_5791_1_4654 p m t ec83087_5791_1_399 ec83087_5791_1_1289 (ec83087_5791_1_2426 p) (ec83087_5791_1_5388 p m t))

omit fit hP hm hL in
private theorem ec83087_5791_1_5401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t)) (ec83087_5791_1_1316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1506 ec83087_5791_1_253) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4655 p m t ec83087_5791_1_253 (ec83087_5791_1_1316 p) (ec83087_5791_1_1768 p) (ec83087_5791_1_5391 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) ec83087_5791_1_253 (ec83087_5791_1_1768 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4656 p m t ec83087_5791_1_253 (ec83087_5791_1_1316 p) (ec83087_5791_1_1768 p) (ec83087_5791_1_5391 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1316 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1506 ec83087_5791_1_253) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4654 p m t ec83087_5791_1_253 (ec83087_5791_1_1316 p) (ec83087_5791_1_1768 p) (ec83087_5791_1_5391 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1601 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_2235) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_2235 (ec83087_5791_1_1601 p) (ec83087_5791_1_5166 p m ν t) (ec83087_5791_1_5370 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_2235 (ec83087_5791_1_5166 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_2235 (ec83087_5791_1_1601 p) (ec83087_5791_1_5166 p m ν t) (ec83087_5791_1_5370 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) ec83087_5791_1_25 ec83087_5791_1_895 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4656 p m t ec83087_5791_1_25 (ec83087_5791_1_1418 p) ec83087_5791_1_895 (ec83087_5791_1_5402 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1418 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1506 ec83087_5791_1_25) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4654 p m t ec83087_5791_1_25 (ec83087_5791_1_1418 p) ec83087_5791_1_895 (ec83087_5791_1_5402 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t)) (ec83087_5791_1_1418 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1506 ec83087_5791_1_25) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4655 p m t ec83087_5791_1_25 (ec83087_5791_1_1418 p) ec83087_5791_1_895 (ec83087_5791_1_5402 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) ec83087_5791_1_518 ec83087_5791_1_1587 → @LT.lt Real Real.instLT ec83087_5791_1_1359 ec83087_5791_1_518 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1732 ec83087_5791_1_1587) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4663 p m t ec83087_5791_1_1359 ec83087_5791_1_518 ec83087_5791_1_1732 ec83087_5791_1_1587 (ec83087_5791_1_5400 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) (ec83087_5791_1_1418 p) ec83087_5791_1_1605 → @Eq Real (ec83087_5791_1_1418 p) (ec83087_5791_1_1316 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1617 ec83087_5791_1_1605) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4662 p m t (ec83087_5791_1_1316 p) (ec83087_5791_1_1418 p) ec83087_5791_1_1617 ec83087_5791_1_1605 (ec83087_5791_1_5403 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5422 :
    ∀ (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3356 m t) (Nat.add ec83087_5791_1_1468 ec83087_5791_1_2355) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3360 m t ec83087_5791_1_1468 ec83087_5791_1_2355 Bool.false Bool.false (ec83087_5791_1_3366 m t ec83087_5791_1_453 (ec83087_5791_1_1526 m) ec83087_5791_1_1082 ec83087_5791_1_1053 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_3356 m t) ec83087_5791_1_280 ec83087_5791_1_865 (nat_lit 2) (ec83087_5791_1_3354 m t (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec83087_5791_1_4822 m t))) (ec83087_5791_1_3351 m t ec83087_5791_1_85 (ec83087_5791_1_1526 m) ec83087_5791_1_897 (ec83087_5791_1_4718 m t)) (ec83087_5791_1_801 (ec83087_5791_1_2774 m) ec83087_5791_1_2894 ec83087_5791_1_453 (ec83087_5791_1_1526 m) ec83087_5791_1_1069 ec83087_5791_1_1172 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2936 m) ec83087_5791_1_280 ec83087_5791_1_793 (nat_lit 2) (ec83087_5791_1_2932 m (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec83087_5791_1_4697 m))) (ec83087_5791_1_2923 m ec83087_5791_1_212 (ec83087_5791_1_1526 m) ec83087_5791_1_1633 (ec83087_5791_1_4270 m)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec83087_5791_1_2943 m ec83087_5791_1_1468 ec83087_5791_1_2355 Bool.false Bool.false (ec83087_5791_1_2944 m ec83087_5791_1_453 ec83087_5791_1_1270 ec83087_5791_1_1082 ec83087_5791_1_1053 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2936 m) ec83087_5791_1_280 ec83087_5791_1_865 (nat_lit 2) (ec83087_5791_1_2923 m (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec83087_5791_1_4697 m))) (ec83087_5791_1_2932 m ec83087_5791_1_85 ec83087_5791_1_1270 ec83087_5791_1_897 (ec83087_5791_1_4582 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec83087_5791_1_1270 ec83087_5791_1_453 ec83087_5791_1_1546)) (ec83087_5791_1_2943 m ec83087_5791_1_1251 ec83087_5791_1_1913 Bool.false Bool.false (ec83087_5791_1_2944 m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_144 m) (nat_lit 0) ec83087_5791_1_1192 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_2936 m)) (ec83087_5791_1_2932 m ec83087_5791_1_417 (ec83087_5791_1_144 m) (ec83087_5791_1_2484 m) (ec83087_5791_1_2935 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 m).1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_2936 m) (ec83087_5791_1_1380 m) (ec83087_5791_1_1526 m) ec83087_5791_1_1563 ec83087_5791_1_1167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_5791_1_2936 m) ec83087_5791_1_1270 (ec83087_5791_1_144 m) ec83087_5791_1_1092 ec83087_5791_1_1198 (ec83087_5791_1_2923 m ec83087_5791_1_85 ec83087_5791_1_1270 ec83087_5791_1_897 (ec83087_5791_1_4582 m)) (ec83087_5791_1_2923 m ec83087_5791_1_417 (ec83087_5791_1_144 m) (ec83087_5791_1_2484 m) (ec83087_5791_1_2935 m))) (ec83087_5791_1_2932 m ec83087_5791_1_212 (ec83087_5791_1_1526 m) ec83087_5791_1_1633 (ec83087_5791_1_4270 m)) (ec83087_5791_1_1387 m)))))) (ec83087_5791_1_3360 m t ec83087_5791_1_1251 ec83087_5791_1_1913 Bool.false Bool.false (ec83087_5791_1_3366 m t OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_457 t) (nat_lit 0) ec83087_5791_1_1192 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_3356 m t)) (ec83087_5791_1_3351 m t ec83087_5791_1_417 (ec83087_5791_1_457 t) (ec83087_5791_1_2969 m t) (ec83087_5791_1_3353 m t)) (ec83087_5791_1_312 t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_3356 m t) (ec83087_5791_1_1727 m t) (ec83087_5791_1_1876 m t) ec83087_5791_1_1563 ec83087_5791_1_1167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_5791_1_3356 m t) (ec83087_5791_1_1526 m) (ec83087_5791_1_457 t) ec83087_5791_1_1092 ec83087_5791_1_1198 (ec83087_5791_1_3354 m t ec83087_5791_1_85 (ec83087_5791_1_1526 m) ec83087_5791_1_897 (ec83087_5791_1_4718 m t)) (ec83087_5791_1_3354 m t ec83087_5791_1_417 (ec83087_5791_1_457 t) (ec83087_5791_1_2969 m t) (ec83087_5791_1_3353 m t))) (ec83087_5791_1_3351 m t ec83087_5791_1_212 (ec83087_5791_1_1876 m t) (ec83087_5791_1_1885 m) (ec83087_5791_1_4448 m t)) (ec83087_5791_1_1709 m t)))

omit fit hP hm hL in
private theorem ec83087_5791_1_5438 :
    @LT.lt Real Real.instLT ec83087_5791_1_458 ec83087_5791_1_257 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 (Nat.add ec83087_5791_1_1607 ec83087_5791_1_2830) ec83087_5791_1_458 ec83087_5791_1_257 (Nat.mul (nat_lit 5865) ec83087_5791_1_883) (Nat.mul (nat_lit 256) ec83087_5791_1_1022) (ec83087_5791_1_2101 ec83087_5791_1_280 ec83087_5791_1_883 (nat_lit 5865) (ec83087_5791_1_2079 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec83087_5791_1_4353)) (ec83087_5791_1_2096 ec83087_5791_1_156 ec83087_5791_1_1022 (nat_lit 256) (ec83087_5791_1_2064 ec83087_5791_1_126 ec83087_5791_1_156 ec83087_5791_1_898 ec83087_5791_1_4111)) (nat_lit 499) ((by decide +kernel)) ec83087_5791_1_5398

omit fit hP hm hL in
private theorem ec83087_5791_1_5439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1506 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4655 p m t (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6338253001141147008514342539257448800)) (ec83087_5791_1_5417 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1506 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4654 p m t (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6338253001141147008514342539257448800)) (ec83087_5791_1_5417 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) (ec83087_5791_1_363 p) ec83087_5791_1_1863 → @LE.le Real Real.instLE (ec83087_5791_1_1418 p) (ec83087_5791_1_363 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1590 ec83087_5791_1_1863) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4668 p m t (ec83087_5791_1_1418 p) (ec83087_5791_1_363 p) ec83087_5791_1_1590 ec83087_5791_1_1863 (ec83087_5791_1_5418 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_5791_1_280) (Nat.mul (nat_lit 1048576) ec83087_5791_1_1540) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4698 p m t (nat_lit 1048576) (ec83087_5791_1_5439 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec83087_5791_1_280) (Nat.mul (nat_lit 70) ec83087_5791_1_1540) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4698 p m t (nat_lit 70) (ec83087_5791_1_5439 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec83087_5791_1_280)) (Nat.mul (nat_lit 18446744073709551616) ec83087_5791_1_1557) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4660 p m t ec83087_5791_1_280 ec83087_5791_1_1557 (nat_lit 18446744073709551616) (ec83087_5791_1_5440 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5451 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2530 (Nat.add ec83087_5791_1_861 ec83087_5791_1_1089) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_2530 ec83087_5791_1_458 ec83087_5791_1_257 ec83087_5791_1_861 ec83087_5791_1_1089 (ec83087_5791_1_2561 ec83087_5791_1_280 ec83087_5791_1_680 (nat_lit 5865) (ec83087_5791_1_2527 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec83087_5791_1_4337)) (ec83087_5791_1_2540 ec83087_5791_1_156 ec83087_5791_1_760 (nat_lit 256) (ec83087_5791_1_2526 ec83087_5791_1_1 ec83087_5791_1_156 ec83087_5791_1_798 ec83087_5791_1_4014)) ec83087_5791_1_5438

omit fit hP hm hL in
private theorem ec83087_5791_1_5455 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2530 ec83087_5791_1_1489 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2530 (Nat.add ec83087_5791_1_1409 ec83087_5791_1_1489) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_2530 ec83087_5791_1_1409 ec83087_5791_1_1489 Bool.true Bool.false ec83087_5791_1_5451

omit fit hP hm hL in
private theorem ec83087_5791_1_5465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add (nat_lit 0) ec83087_5791_1_1540) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4663 p m t OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 (nat_lit 0) ec83087_5791_1_1540 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_4658 p m t)) (ec83087_5791_1_5439 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5466 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add (nat_lit 0) ec83087_5791_1_1540) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_5465 p m t OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

omit fit hP hm hL in
private theorem ec83087_5791_1_5470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_221) ec83087_5791_1_2744 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1601 p) ec83087_5791_1_221)) (Nat.add ec83087_5791_1_3367 ec83087_5791_1_2744) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5195 p m ν t (ec83087_5791_1_1601 p) ec83087_5791_1_221 ec83087_5791_1_3367 ec83087_5791_1_2744 (ec83087_5791_1_5395 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) (ec83087_5791_1_1316 p) ec83087_5791_1_1634 → @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_1316 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1596 ec83087_5791_1_1634) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4663 p m t ec83087_5791_1_534 (ec83087_5791_1_1316 p) ec83087_5791_1_1596 ec83087_5791_1_1634 (ec83087_5791_1_5449 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @Eq Real (ec83087_5791_1_1305 p) (ec83087_5791_1_284 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1959 ec83087_5791_1_1962) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4662 p m t (ec83087_5791_1_284 p) (ec83087_5791_1_1305 p) ec83087_5791_1_1959 ec83087_5791_1_1962 (ec83087_5791_1_4660 p m t (ec83087_5791_1_157 p) ec83087_5791_1_1892 (nat_lit 20) (ec83087_5791_1_4654 p m t ec83087_5791_1_1222 (ec83087_5791_1_157 p) (ec83087_5791_1_4100 p) (ec83087_5791_1_5360 p m t))) (ec83087_5791_1_4655 p m t ec83087_5791_1_1258 (ec83087_5791_1_1305 p) (ec83087_5791_1_4214 p) (ec83087_5791_1_5356 p m t))

omit fit hP hm hL in
private theorem ec83087_5791_1_5482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1959 ec83087_5791_1_1962) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_5481 p m t (ec83087_5791_1_1106 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_221) ec83087_5791_1_2723 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1601 p) ec83087_5791_1_221)) (Nat.add ec83087_5791_1_3371 ec83087_5791_1_2723) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5214 p m ν t (ec83087_5791_1_1601 p) ec83087_5791_1_221 ec83087_5791_1_3371 ec83087_5791_1_2723 (ec83087_5791_1_5408 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5486 :
    ∀ (m : Nat) (t : Int), @LE.le Real Real.instLE ec83087_5791_1_453 (ec83087_5791_1_1876 m t) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_801 (ec83087_5791_1_3203 m t) ec83087_5791_1_2894 ec83087_5791_1_453 (ec83087_5791_1_1876 m t) ec83087_5791_1_1069 ec83087_5791_1_1172 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_3356 m t) ec83087_5791_1_280 ec83087_5791_1_793 (nat_lit 2) (ec83087_5791_1_3351 m t (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec83087_5791_1_4822 m t))) (ec83087_5791_1_3354 m t ec83087_5791_1_212 (ec83087_5791_1_1876 m t) (ec83087_5791_1_1885 m) (ec83087_5791_1_4448 m t)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec83087_5791_1_5422 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5487 :
    ∀ (m : Nat) (t : Int), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) ec83087_5791_1_280) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec83087_5791_1_1876 m t)) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_147 (nat_lit 1) (nat_lit 0) ec83087_5791_1_280 (ec83087_5791_1_1876 m t) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842 (ec83087_5791_1_5486 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.mul (Nat.succ (nat_lit 1584563250285286751870741567661670329)) ec83087_5791_1_1583) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4665 p m t ec83087_5791_1_1583 Bool.true (nat_lit 1584563250285286751870741567661670329) (ec83087_5791_1_5466 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (Nat.add ec83087_5791_1_5411 (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) ec83087_5791_1_5411 s → @LE.le Real Real.instLE x y :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_5411

omit fit hP hm hL in
private theorem ec83087_5791_1_5496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_1876 m t) kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (Nat.add ec83087_5791_1_5411 (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) ec83087_5791_1_5411 s → @LE.le Real Real.instLE (ec83087_5791_1_1876 m t) y :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5492 p m ν t (ec83087_5791_1_1876 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_1876 m t) kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_5791_1_144 m))) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (Nat.add ec83087_5791_1_5411 (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) ec83087_5791_1_5411 s → @LE.le Real Real.instLE (ec83087_5791_1_1876 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_5791_1_144 m)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5496 p m ν t (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_5791_1_144 m))

omit fit hP hm hL in
private theorem ec83087_5791_1_5507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_1876 m t) ec83087_5791_1_3038 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_5791_1_144 m))) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (Nat.add ec83087_5791_1_5411 (Nat.mul (Nat.succ n) (Nat.add ky ec83087_5791_1_3038)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) ec83087_5791_1_5411 s → @LE.le Real Real.instLE (ec83087_5791_1_1876 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_5791_1_144 m)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5497 p m ν t ec83087_5791_1_3038

omit fit hP hm hL in
private theorem ec83087_5791_1_5508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1601 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_2488) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_2488 (ec83087_5791_1_1601 p) (ec83087_5791_1_5258 p m ν t) (ec83087_5791_1_5382 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2488 (ec83087_5791_1_5258 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2488 (ec83087_5791_1_1601 p) (ec83087_5791_1_5258 p m ν t) (ec83087_5791_1_5382 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5511 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2530 (Nat.add ec83087_5791_1_1409 ec83087_5791_1_1489) (Bool.or Bool.true Bool.false) :=
  ec83087_5791_1_5455 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_2530 ec83087_5791_1_1396 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_2530 ec83087_5791_1_156 ec83087_5791_1_1693 ec83087_5791_1_822 ec83087_5791_1_1067 (ec83087_5791_1_2527 ec83087_5791_1_1 ec83087_5791_1_156 ec83087_5791_1_798 ec83087_5791_1_4014) (ec83087_5791_1_2526 ec83087_5791_1_207 ec83087_5791_1_1693 ec83087_5791_1_1280 ec83087_5791_1_2529) ec83087_5791_1_2424))

omit fit hP hm hL in
private theorem ec83087_5791_1_5512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.mul (Nat.succ (nat_lit 6553599)) ec83087_5791_1_2981) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4665 p m t ec83087_5791_1_2981 Bool.false (nat_lit 6553599) (ec83087_5791_1_5482 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_1876 m t) ec83087_5791_1_3038 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_5791_1_144 m))) (Nat.mul (nat_lit 4) ec83087_5791_1_3101) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (Nat.add ec83087_5791_1_5411 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec83087_5791_1_3101) ec83087_5791_1_3038)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) ec83087_5791_1_5411 s → @LE.le Real Real.instLE (ec83087_5791_1_1876 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_5791_1_144 m)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5507 p m ν t (Nat.mul (nat_lit 4) ec83087_5791_1_3101)

omit fit hP hm hL in
private theorem ec83087_5791_1_5517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) ec83087_5791_1_2491 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1652 ec83087_5791_1_2491) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4664 p m t ec83087_5791_1_1652 ec83087_5791_1_2491 Bool.true Bool.true (ec83087_5791_1_5491 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1672 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2331 ec83087_5791_1_2187) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5186 p m ν t ec83087_5791_1_2187 (ec83087_5791_1_1672 p) (ec83087_5791_1_5150 p m ν t) (ec83087_5791_1_5394 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_2187 (ec83087_5791_1_5150 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_2187 (ec83087_5791_1_1672 p) (ec83087_5791_1_5150 p m ν t) (ec83087_5791_1_5394 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (ec83087_5791_1_1672 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 ec83087_5791_1_2187) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5190 p m ν t ec83087_5791_1_2187 (ec83087_5791_1_1672 p) (ec83087_5791_1_5150 p m ν t) (ec83087_5791_1_5394 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) ec83087_5791_1_3842 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_3009 ec83087_5791_1_3842) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4664 p m t ec83087_5791_1_3009 ec83087_5791_1_3842 Bool.false Bool.false (ec83087_5791_1_5512 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1250 p) ec83087_5791_1_451) (Nat.add ec83087_5791_1_2115 ec83087_5791_1_1589) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4667 p m t (ec83087_5791_1_1250 p) ec83087_5791_1_451 ec83087_5791_1_2115 ec83087_5791_1_1589 (ec83087_5791_1_5126 p m t) (ec83087_5791_1_5447 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5528 :
    @LT.lt Real Real.instLT ec83087_5791_1_458 ec83087_5791_1_1749 :=
  ec83087_5791_1_701 ec83087_5791_1_2310 (Nat.add ec83087_5791_1_1409 ec83087_5791_1_1489) ec83087_5791_1_458 ec83087_5791_1_1749 ec83087_5791_1_784 (Nat.mul (nat_lit 256) ec83087_5791_1_1064) (ec83087_5791_1_2540 ec83087_5791_1_280 ec83087_5791_1_650 (nat_lit 5865) (ec83087_5791_1_2526 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec83087_5791_1_4337)) (ec83087_5791_1_2561 ec83087_5791_1_1693 ec83087_5791_1_1064 (nat_lit 256) (ec83087_5791_1_2527 ec83087_5791_1_207 ec83087_5791_1_1693 ec83087_5791_1_1280 ec83087_5791_1_2529)) (nat_lit 0) ((by decide +kernel)) ec83087_5791_1_5511

omit fit hP hm hL in
private theorem ec83087_5791_1_5529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1672 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_2204) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_2204 (ec83087_5791_1_1672 p) (ec83087_5791_1_5152 p m ν t) (ec83087_5791_1_5409 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_2204 (ec83087_5791_1_5152 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_2204 (ec83087_5791_1_1672 p) (ec83087_5791_1_5152 p m ν t) (ec83087_5791_1_5409 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (ec83087_5791_1_1672 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_2204) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_2204 (ec83087_5791_1_1672 p) (ec83087_5791_1_5152 p m ν t) (ec83087_5791_1_5409 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_724 t) ec83087_5791_1_1365) (Nat.add ec83087_5791_1_2033 ec83087_5791_1_1737) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4667 p m t (ec83087_5791_1_724 t) ec83087_5791_1_1365 ec83087_5791_1_2033 ec83087_5791_1_1737 (ec83087_5791_1_4655 p m t ec83087_5791_1_1374 (ec83087_5791_1_724 t) (ec83087_5791_1_4461 p m t) (ec83087_5791_1_5298 p m t)) (ec83087_5791_1_5399 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5543 :
    ∀ (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3010 m t) (Nat.add ec83087_5791_1_1337 ec83087_5791_1_1000) Bool.false :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3033 m t (ec83087_5791_1_563 ec83087_5791_1_1365) (ec83087_5791_1_1889 m t) ec83087_5791_1_1337 ec83087_5791_1_1000 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_5791_1_3010 m t) ec83087_5791_1_465 ec83087_5791_1_1365 ec83087_5791_1_609 ec83087_5791_1_1040 (ec83087_5791_1_3011 m t (nat_lit 1) ec83087_5791_1_465 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_5791_1_4573 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_3010 m t) ec83087_5791_1_1289 ec83087_5791_1_937 (nat_lit 1) (ec83087_5791_1_3011 m t ec83087_5791_1_72 ec83087_5791_1_1289 ec83087_5791_1_1016 (ec83087_5791_1_4329 m t)))) (ec83087_5791_1_3013 m t ec83087_5791_1_172 (ec83087_5791_1_1889 m t) ec83087_5791_1_1728 (ec83087_5791_1_3015 m t)) (ec83087_5791_1_5487 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2599 p) (Nat.add ec83087_5791_1_861 ec83087_5791_1_1169) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2599 p) ec83087_5791_1_458 ec83087_5791_1_1749 ec83087_5791_1_861 ec83087_5791_1_1169 (ec83087_5791_1_2609 p ec83087_5791_1_280 ec83087_5791_1_680 (nat_lit 5865) (ec83087_5791_1_2591 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec83087_5791_1_4370 p))) (ec83087_5791_1_2605 p ec83087_5791_1_1693 ec83087_5791_1_1067 (nat_lit 256) (ec83087_5791_1_2582 p ec83087_5791_1_207 ec83087_5791_1_1693 (ec83087_5791_1_1327 p) (ec83087_5791_1_2577 p))) ec83087_5791_1_5528

omit fit hP hm hL in
private theorem ec83087_5791_1_5563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2599 p) ec83087_5791_1_1486 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2599 p) (Nat.add ec83087_5791_1_1442 ec83087_5791_1_1486) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2599 p) ec83087_5791_1_1442 ec83087_5791_1_1486 Bool.true Bool.false (ec83087_5791_1_5551 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @Eq Real (ec83087_5791_1_1381 p) (ec83087_5791_1_605 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1910 ec83087_5791_1_1819) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4662 p m t (ec83087_5791_1_605 p) (ec83087_5791_1_1381 p) ec83087_5791_1_1910 ec83087_5791_1_1819 (ec83087_5791_1_4660 p m t (ec83087_5791_1_363 p) ec83087_5791_1_1855 (nat_lit 10000) (ec83087_5791_1_4654 p m t ec83087_5791_1_1171 (ec83087_5791_1_363 p) (ec83087_5791_1_4007 p) (ec83087_5791_1_5367 p m t))) (ec83087_5791_1_4655 p m t ec83087_5791_1_1031 (ec83087_5791_1_1381 p) (ec83087_5791_1_3827 p) (ec83087_5791_1_5375 p m t))

omit fit hP hm hL in
private theorem ec83087_5791_1_5570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @LE.le Real Real.instLE (ec83087_5791_1_1417 p) (ec83087_5791_1_157 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1714 ec83087_5791_1_1899) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4668 p m t (ec83087_5791_1_1417 p) (ec83087_5791_1_157 p) ec83087_5791_1_1714 ec83087_5791_1_1899 (ec83087_5791_1_4654 p m t ec83087_5791_1_615 (ec83087_5791_1_1417 p) (ec83087_5791_1_2991 p) (ec83087_5791_1_5383 p m t)) (ec83087_5791_1_4655 p m t ec83087_5791_1_1222 (ec83087_5791_1_157 p) (ec83087_5791_1_4100 p) (ec83087_5791_1_5360 p m t))

omit fit hP hm hL in
private theorem ec83087_5791_1_5571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1910 ec83087_5791_1_1819) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_5569 p m t (ec83087_5791_1_1189 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1714 ec83087_5791_1_1899) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_5570 p m t (ec83087_5791_1_2049 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_221) ec83087_5791_1_2979 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1601 p) ec83087_5791_1_221)) (Nat.add ec83087_5791_1_3683 ec83087_5791_1_2979) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5323 p m ν t (ec83087_5791_1_1601 p) ec83087_5791_1_221 ec83087_5791_1_3683 ec83087_5791_1_2979 (ec83087_5791_1_5508 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5791_1_1672 p))) (Nat.mul (nat_lit 2) ec83087_5791_1_3331) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5193 p m ν t (ec83087_5791_1_1672 p) ec83087_5791_1_3331 (nat_lit 2) (ec83087_5791_1_5522 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.mul (Nat.succ (nat_lit 8589934591999)) ec83087_5791_1_2836) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4665 p m t ec83087_5791_1_2836 Bool.false (nat_lit 8589934591999) (ec83087_5791_1_5571 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.mul (Nat.succ (nat_lit 131071999)) ec83087_5791_1_2791) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4665 p m t ec83087_5791_1_2791 Bool.false (nat_lit 131071999) (ec83087_5791_1_5572 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5791_1_1672 p))) (Nat.mul (nat_lit 2) ec83087_5791_1_3344) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5211 p m ν t (ec83087_5791_1_1672 p) ec83087_5791_1_3344 (nat_lit 2) (ec83087_5791_1_5529 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5593 :
    ∀ (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3010 m t) (Nat.add ec83087_5791_1_975 ec83087_5791_1_1662) (Bool.or Bool.true Bool.false) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3018 m t ec83087_5791_1_975 ec83087_5791_1_1662 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_3010 m t) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1289 (nat_lit 0) ec83087_5791_1_797 (ec83087_5791_1_3022 m t) (ec83087_5791_1_3013 m t ec83087_5791_1_72 ec83087_5791_1_1289 ec83087_5791_1_1016 (ec83087_5791_1_4329 m t)) ec83087_5791_1_4989) (ec83087_5791_1_5543 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5615 :
    ∀ (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3010 m t) (Nat.add ec83087_5791_1_781 ec83087_5791_1_2001) (Bool.or Bool.false Bool.true) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3018 m t ec83087_5791_1_781 ec83087_5791_1_2001 Bool.false Bool.true (ec83087_5791_1_3033 m t OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_465 (nat_lit 0) ec83087_5791_1_603 (ec83087_5791_1_3022 m t) (ec83087_5791_1_3013 m t (nat_lit 1) ec83087_5791_1_465 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_5791_1_4573 m t)) ec83087_5791_1_946) (ec83087_5791_1_5593 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2599 p) (Nat.add ec83087_5791_1_1442 ec83087_5791_1_1486) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_5563 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2599 p) ec83087_5791_1_1399 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_2599 p) ec83087_5791_1_1693 (ec83087_5791_1_410 p) ec83087_5791_1_1064 ec83087_5791_1_760 (ec83087_5791_1_2591 p ec83087_5791_1_207 ec83087_5791_1_1693 (ec83087_5791_1_1327 p) (ec83087_5791_1_2577 p)) (ec83087_5791_1_2582 p ec83087_5791_1_1 (ec83087_5791_1_410 p) ec83087_5791_1_798 (ec83087_5791_1_4042 p)) (ec83087_5791_1_5138 p)))

omit fit hP hm hL in
private theorem ec83087_5791_1_5620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_2219 m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2331 ec83087_5791_1_2127) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5186 p m ν t ec83087_5791_1_2127 (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_5132 p m ν t) (ec83087_5791_1_5523 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_2127 (ec83087_5791_1_5132 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_2127 (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_5132 p m ν t) (ec83087_5791_1_5523 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (ec83087_5791_1_2219 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 ec83087_5791_1_2127) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5190 p m ν t ec83087_5791_1_2127 (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_5132 p m ν t) (ec83087_5791_1_5523 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @Eq Real (ec83087_5791_1_1417 p) (ec83087_5791_1_1315 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1764 ec83087_5791_1_1710) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4662 p m t (ec83087_5791_1_1315 p) (ec83087_5791_1_1417 p) ec83087_5791_1_1764 ec83087_5791_1_1710 (ec83087_5791_1_4654 p m t ec83087_5791_1_827 (ec83087_5791_1_1315 p) (ec83087_5791_1_3498 p) (ec83087_5791_1_5381 p m t)) (ec83087_5791_1_4655 p m t ec83087_5791_1_615 (ec83087_5791_1_1417 p) (ec83087_5791_1_2991 p) (ec83087_5791_1_5383 p m t))

omit fit hP hm hL in
private theorem ec83087_5791_1_5624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1764 ec83087_5791_1_1710) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_5623 p m t (ec83087_5791_1_1377 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_2118 (ec83087_5791_1_5135 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_2118 (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_5135 p m ν t) (ec83087_5791_1_5530 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_2219 m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_2118) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_2118 (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_5135 p m ν t) (ec83087_5791_1_5530 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (ec83087_5791_1_2219 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_2118) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_2118 (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_5135 p m ν t) (ec83087_5791_1_5530 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @LE.le Real Real.instLE (ec83087_5791_1_1418 p) (ec83087_5791_1_363 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1590 ec83087_5791_1_1863) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_5442 p m t (ec83087_5791_1_4655 p m t ec83087_5791_1_1171 (ec83087_5791_1_363 p) (ec83087_5791_1_4007 p) (ec83087_5791_1_5367 p m t))

omit fit hP hm hL in
private theorem ec83087_5791_1_5633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2446 (ec83087_5791_1_5236 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2446 (ec83087_5791_1_1672 p) (ec83087_5791_1_5236 p m ν t) (ec83087_5791_1_5510 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1590 ec83087_5791_1_1863) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_5632 p m t (ec83087_5791_1_2104 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5637 :
    ∀ (m : Nat) (t : Int), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1889 m t) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_668 (ec83087_5791_1_2870 m t) (ec83087_5791_1_958 ec83087_5791_1_2001) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1889 m t) (nat_lit 0) ec83087_5791_1_1024 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_5791_1_3010 m t)) (ec83087_5791_1_3011 m t ec83087_5791_1_172 (ec83087_5791_1_1889 m t) ec83087_5791_1_1728 (ec83087_5791_1_3015 m t)) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_5615 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5638 :
    ∀ (m : Nat) (t : Int), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1889 m t) :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1889 m t) (ec83087_5791_1_5637 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5639 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec83087_5791_1_1889 m t))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec83087_5791_1_1250 p))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec83087_5791_1_1889 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec83087_5791_1_1250 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_274 (ec83087_5791_1_1889 m t) (ec83087_5791_1_1250 p) (ec83087_5791_1_5637 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5641 :
    ∀ (m : Nat) (t : Int), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1889 m t))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1889 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (m : Nat) (t : Int) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_5791_1_1889 m t)).2.1 (ec83087_5791_1_5638 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.mul (Nat.succ (nat_lit 131071999)) ec83087_5791_1_2706) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4665 p m t ec83087_5791_1_2706 Bool.false (nat_lit 131071999) (ec83087_5791_1_5624 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (ec83087_5791_1_2035 p) ec83087_5791_1_2656 → @Eq Real (ec83087_5791_1_2035 p) (ec83087_5791_1_1721 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3373 ec83087_5791_1_2656) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5200 p m ν t (ec83087_5791_1_1721 p) (ec83087_5791_1_2035 p) ec83087_5791_1_3373 ec83087_5791_1_2656 (ec83087_5791_1_5579 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_2035 p) ec83087_5791_1_2670 → @Eq Real (ec83087_5791_1_2035 p) (ec83087_5791_1_1721 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3372 ec83087_5791_1_2670) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5212 p m ν t (ec83087_5791_1_1721 p) (ec83087_5791_1_2035 p) ec83087_5791_1_3372 ec83087_5791_1_2670 (ec83087_5791_1_5587 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_458 (ec83087_5791_1_633 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_701 (ec83087_5791_1_2380 p) (Nat.add ec83087_5791_1_1442 ec83087_5791_1_1486) ec83087_5791_1_458 (ec83087_5791_1_633 p) ec83087_5791_1_784 (Nat.mul (nat_lit 256) ec83087_5791_1_822) (ec83087_5791_1_2605 p ec83087_5791_1_280 ec83087_5791_1_650 (nat_lit 5865) (ec83087_5791_1_2582 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec83087_5791_1_4370 p))) (ec83087_5791_1_2609 p (ec83087_5791_1_410 p) ec83087_5791_1_822 (nat_lit 256) (ec83087_5791_1_2591 p ec83087_5791_1_1 (ec83087_5791_1_410 p) ec83087_5791_1_798 (ec83087_5791_1_4042 p))) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_5616 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.mul (Nat.succ (nat_lit 85899345919999999)) ec83087_5791_1_2657) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4665 p m t ec83087_5791_1_2657 Bool.false (nat_lit 85899345919999999) (ec83087_5791_1_5636 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @LE.le Real Real.instLE (ec83087_5791_1_1889 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_724 t) ec83087_5791_1_1365) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1984 ec83087_5791_1_2859) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4668 p m t (ec83087_5791_1_1889 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_724 t) ec83087_5791_1_1365) ec83087_5791_1_1984 ec83087_5791_1_2859 (ec83087_5791_1_4654 p m t ec83087_5791_1_1298 (ec83087_5791_1_1889 m t) (ec83087_5791_1_4331 p) (ec83087_5791_1_5338 p m t)) (ec83087_5791_1_5532 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) ec83087_5791_1_2832 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_2715 ec83087_5791_1_2832) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4664 p m t ec83087_5791_1_2715 ec83087_5791_1_2832 Bool.false Bool.false (ec83087_5791_1_5659 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) (Nat.add ec83087_5791_1_850 ec83087_5791_1_1144) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2281 p) ec83087_5791_1_458 (ec83087_5791_1_633 p) ec83087_5791_1_850 ec83087_5791_1_1144 (ec83087_5791_1_2290 p ec83087_5791_1_280 ec83087_5791_1_548 (nat_lit 5865) (ec83087_5791_1_2269 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec83087_5791_1_4290 p))) (ec83087_5791_1_2293 p (ec83087_5791_1_410 p) ec83087_5791_1_990 (nat_lit 256) (ec83087_5791_1_2280 p ec83087_5791_1_251 (ec83087_5791_1_410 p) (ec83087_5791_1_1750 p) (ec83087_5791_1_2253 p))) (ec83087_5791_1_5657 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) (Nat.mul (Nat.succ (nat_lit 299)) ec83087_5791_1_1466) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2294 p ec83087_5791_1_1466 Bool.true (nat_lit 299) (ec83087_5791_1_5678 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) ec83087_5791_1_1523 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) (Nat.add ec83087_5791_1_1532 ec83087_5791_1_1523) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2281 p) ec83087_5791_1_1532 ec83087_5791_1_1523 Bool.true Bool.false (ec83087_5791_1_5682 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (ec83087_5791_1_262 m) ec83087_5791_1_3136 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_262 m)) (Nat.add ec83087_5791_1_3302 ec83087_5791_1_3136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5194 p m ν t (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_262 m) ec83087_5791_1_3302 ec83087_5791_1_3136 (ec83087_5791_1_5622 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (ec83087_5791_1_2097 m ν t) ec83087_5791_1_3923 → @Eq Real (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_2097 m ν t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3312 ec83087_5791_1_3923) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5199 p m ν t (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_2097 m ν t) ec83087_5791_1_3312 ec83087_5791_1_3923 (ec83087_5791_1_5620 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_262 m) ec83087_5791_1_3117 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_262 m)) (Nat.add ec83087_5791_1_3304 ec83087_5791_1_3117) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5215 p m ν t (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_262 m) ec83087_5791_1_3304 ec83087_5791_1_3117 (ec83087_5791_1_5627 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_2097 m ν t) ec83087_5791_1_3927 → @Eq Real (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_2097 m ν t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3307 ec83087_5791_1_3927) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5209 p m ν t (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_2097 m ν t) ec83087_5791_1_3307 ec83087_5791_1_3927 (ec83087_5791_1_5626 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) (Nat.add ec83087_5791_1_1532 ec83087_5791_1_1523) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_5686 p (ec83087_5791_1_2294 p ec83087_5791_1_1458 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_2281 p) (ec83087_5791_1_538 p) (ec83087_5791_1_1379 p) ec83087_5791_1_1136 ec83087_5791_1_835 (ec83087_5791_1_2290 p (ec83087_5791_1_410 p) ec83087_5791_1_1052 (nat_lit 300) (ec83087_5791_1_2269 p ec83087_5791_1_251 (ec83087_5791_1_410 p) (ec83087_5791_1_1750 p) (ec83087_5791_1_2253 p))) (ec83087_5791_1_2280 p ec83087_5791_1_17 (ec83087_5791_1_1379 p) ec83087_5791_1_774 (ec83087_5791_1_3875 p)) (ec83087_5791_1_1191 p)))

omit fit hP hm hL in
private theorem ec83087_5791_1_5706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5791_1_1305 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1250 p) ec83087_5791_1_451) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1998 ec83087_5791_1_2845) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4663 p m t (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5791_1_1305 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1250 p) ec83087_5791_1_451) ec83087_5791_1_1998 ec83087_5791_1_2845 (ec83087_5791_1_4660 p m t (ec83087_5791_1_1305 p) ec83087_5791_1_1953 (nat_lit 65536) (ec83087_5791_1_4654 p m t ec83087_5791_1_1258 (ec83087_5791_1_1305 p) (ec83087_5791_1_4214 p) (ec83087_5791_1_5356 p m t))) (ec83087_5791_1_5526 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5707 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1998 ec83087_5791_1_2845) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_5706 p m t ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_5791_1_1250 p)).2.1 (ec83087_5791_1_732 p))

omit fit hP hm hL in
private theorem ec83087_5791_1_5711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_4658 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1315 p) ec83087_5791_1_451) (Nat.add ec83087_5791_1_1771 ec83087_5791_1_1589) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4667 p m t (ec83087_5791_1_1315 p) ec83087_5791_1_451 ec83087_5791_1_1771 ec83087_5791_1_1589 (ec83087_5791_1_4655 p m t ec83087_5791_1_827 (ec83087_5791_1_1315 p) (ec83087_5791_1_3498 p) (ec83087_5791_1_5381 p m t)) (ec83087_5791_1_5447 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5738 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.mul (Nat.succ (nat_lit 99)) ec83087_5791_1_3558) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4665 p m t ec83087_5791_1_3558 Bool.true (nat_lit 99) (ec83087_5791_1_5707 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5740 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (ec83087_5791_1_1928 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 ec83087_5791_1_2090) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5190 p m ν t ec83087_5791_1_2090 (ec83087_5791_1_1928 p) (ec83087_5791_1_5115 p m ν t) (ec83087_5791_1_5621 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_2090 (ec83087_5791_1_5115 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_2090 (ec83087_5791_1_1928 p) (ec83087_5791_1_5115 p m ν t) (ec83087_5791_1_5621 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @Eq Real (ec83087_5791_1_1418 p) (ec83087_5791_1_1316 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1617 ec83087_5791_1_1605) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_5421 p m t (ec83087_5791_1_5419 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5744 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1617 ec83087_5791_1_1605) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_5743 p m t (ec83087_5791_1_1375 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_504 (ec83087_5791_1_1435 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) (Nat.add ec83087_5791_1_1532 ec83087_5791_1_1523) ec83087_5791_1_504 (ec83087_5791_1_1435 p) (Nat.mul (nat_lit 439875) ec83087_5791_1_674) (Nat.mul (nat_lit 64) ec83087_5791_1_804) (ec83087_5791_1_2293 p ec83087_5791_1_280 ec83087_5791_1_674 (nat_lit 439875) (ec83087_5791_1_2280 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec83087_5791_1_4290 p))) (ec83087_5791_1_2290 p (ec83087_5791_1_1379 p) ec83087_5791_1_804 (nat_lit 64) (ec83087_5791_1_2269 p ec83087_5791_1_17 (ec83087_5791_1_1379 p) ec83087_5791_1_774 (ec83087_5791_1_3875 p))) (nat_lit 3) ((by decide +kernel)) (ec83087_5791_1_5705 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (ec83087_5791_1_1928 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_2067) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_2067 (ec83087_5791_1_1928 p) (ec83087_5791_1_5122 p m ν t) (ec83087_5791_1_5625 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_2067 (ec83087_5791_1_5122 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_2067 (ec83087_5791_1_1928 p) (ec83087_5791_1_5122 p m ν t) (ec83087_5791_1_5625 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) ec83087_5791_1_3147 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_3622 ec83087_5791_1_3147) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4664 p m t ec83087_5791_1_3622 ec83087_5791_1_3147 Bool.true Bool.true (ec83087_5791_1_5738 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.mul (Nat.succ (nat_lit 85899345919999999)) ec83087_5791_1_2420) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4665 p m t ec83087_5791_1_2420 Bool.false (nat_lit 85899345919999999) (ec83087_5791_1_5744 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_3215 ec83087_5791_1_2887) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4664 p m t ec83087_5791_1_3215 ec83087_5791_1_2887 Bool.false Bool.false (ec83087_5791_1_4665 p m t ec83087_5791_1_3192 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_5791_1_4658 p m t) (ec83087_5791_1_1319 p) (ec83087_5791_1_1250 p) ec83087_5791_1_2088 ec83087_5791_1_2115 (ec83087_5791_1_4654 p m t ec83087_5791_1_1428 (ec83087_5791_1_1319 p) (ec83087_5791_1_4512 p m t) (ec83087_5791_1_5127 p m t)) (ec83087_5791_1_5126 p m t) (ec83087_5791_1_1285 p))) (ec83087_5791_1_5580 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @LT.lt Real Real.instLT ec83087_5791_1_1359 ec83087_5791_1_518 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1732 ec83087_5791_1_1587) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_5420 p m t (ec83087_5791_1_5448 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1732 ec83087_5791_1_1587) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_5773 p m t OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

omit fit hP hm hL in
private theorem ec83087_5791_1_5775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_1316 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1596 ec83087_5791_1_1634) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_5472 p m t (ec83087_5791_1_5401 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) ec83087_5791_1_2749 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_2485 ec83087_5791_1_2749) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4664 p m t ec83087_5791_1_2485 ec83087_5791_1_2749 Bool.false Bool.false (ec83087_5791_1_5762 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.add ec83087_5791_1_1078 ec83087_5791_1_1194) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2951 p ec83087_5791_1_504 (ec83087_5791_1_1435 p) ec83087_5791_1_1078 ec83087_5791_1_1194 (ec83087_5791_1_2938 p ec83087_5791_1_280 ec83087_5791_1_880 (nat_lit 439875) (ec83087_5791_1_2928 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec83087_5791_1_4679 p))) (ec83087_5791_1_2947 p (ec83087_5791_1_1379 p) ec83087_5791_1_1170 (nat_lit 64) (ec83087_5791_1_2930 p ec83087_5791_1_170 (ec83087_5791_1_1379 p) ec83087_5791_1_1385 (ec83087_5791_1_4268 p))) (ec83087_5791_1_5745 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5806 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_2219 m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_2409) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_2409 (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_5223 p m ν t) (ec83087_5791_1_5633 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2409 (ec83087_5791_1_5223 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2409 (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_5223 p m ν t) (ec83087_5791_1_5633 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5808 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_2219 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_2409) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_2409 (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_5223 p m ν t) (ec83087_5791_1_5633 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5809 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.mul (Nat.succ (nat_lit 9)) ec83087_5791_1_1553) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2945 p ec83087_5791_1_1553 Bool.true (nat_lit 9) (ec83087_5791_1_5796 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) ec83087_5791_1_1188 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.add ec83087_5791_1_1608 ec83087_5791_1_1188) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2961 p ec83087_5791_1_1608 ec83087_5791_1_1188 Bool.true Bool.true (ec83087_5791_1_5809 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5838 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.add ec83087_5791_1_1608 ec83087_5791_1_1188) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_5811 p (ec83087_5791_1_2945 p ec83087_5791_1_976 Bool.true (nat_lit 4370077) (ec83087_5791_1_2951 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 (nat_lit 0) ec83087_5791_1_780 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_2916 p)) (ec83087_5791_1_4744 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

omit fit hP hm hL in
private theorem ec83087_5791_1_5857 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (ec83087_5791_1_2462 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 ec83087_5791_1_2020) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5190 p m ν t ec83087_5791_1_2020 (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_5076 p m ν t) (ec83087_5791_1_5741 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_2020 (ec83087_5791_1_5076 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_2020 (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_5076 p m ν t) (ec83087_5791_1_5741 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5859 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_2462 m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2331 ec83087_5791_1_2020) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5186 p m ν t ec83087_5791_1_2020 (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_5076 p m ν t) (ec83087_5791_1_5741 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5870 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (ec83087_5791_1_2462 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_2030) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_2030 (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_5080 p m ν t) (ec83087_5791_1_5748 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5871 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_2462 m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_2030) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_2030 (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_5080 p m ν t) (ec83087_5791_1_5748 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5872 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_2030 (ec83087_5791_1_5080 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_2030 (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_5080 p m ν t) (ec83087_5791_1_5748 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5892 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (ec83087_5791_1_262 m) ec83087_5791_1_3470 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_262 m)) (Nat.add ec83087_5791_1_3624 ec83087_5791_1_3470) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5313 p m ν t (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_262 m) ec83087_5791_1_3624 ec83087_5791_1_3470 (ec83087_5791_1_5808 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5899 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (ec83087_5791_1_2097 m ν t) ec83087_5791_1_4083 → @Eq Real (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_2097 m ν t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3625 ec83087_5791_1_4083) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5321 p m ν t (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_2097 m ν t) ec83087_5791_1_3625 ec83087_5791_1_4083 (ec83087_5791_1_5806 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5931 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (ec83087_5791_1_2367 m ν t) ec83087_5791_1_4095 → @Eq Real (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_2367 m ν t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3255 ec83087_5791_1_4095) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5199 p m ν t (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_2367 m ν t) ec83087_5791_1_3255 ec83087_5791_1_4095 (ec83087_5791_1_5859 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5932 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_2367 m ν t) ec83087_5791_1_4091 → @Eq Real (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_2367 m ν t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3241 ec83087_5791_1_4091) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5209 p m ν t (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_2367 m ν t) ec83087_5791_1_3241 ec83087_5791_1_4091 (ec83087_5791_1_5871 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5934 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_1928 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_2369) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_2369 (ec83087_5791_1_1928 p) (ec83087_5791_1_5181 p m ν t) (ec83087_5791_1_5807 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5935 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2369 (ec83087_5791_1_5181 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2369 (ec83087_5791_1_1928 p) (ec83087_5791_1_5181 p m ν t) (ec83087_5791_1_5807 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5940 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.add ec83087_5791_1_2065 ec83087_5791_1_1996) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2961 p ec83087_5791_1_2065 ec83087_5791_1_1996 Bool.true Bool.true (ec83087_5791_1_2961 p ec83087_5791_1_1235 ec83087_5791_1_1653 Bool.false Bool.true (ec83087_5791_1_2945 p ec83087_5791_1_1154 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_2916 p) ec83087_5791_1_465 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1100 (nat_lit 0) (ec83087_5791_1_2928 p ec83087_5791_1_136 ec83087_5791_1_465 ec83087_5791_1_860 (ec83087_5791_1_4551 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_5791_1_2916 p)) ec83087_5791_1_956)) (ec83087_5791_1_2945 p ec83087_5791_1_1599 Bool.true (nat_lit 4095) (ec83087_5791_1_2951 p ec83087_5791_1_1324 ec83087_5791_1_461 ec83087_5791_1_1245 ec83087_5791_1_991 (ec83087_5791_1_2938 p ec83087_5791_1_1289 ec83087_5791_1_1218 (nat_lit 10) (ec83087_5791_1_2928 p ec83087_5791_1_388 ec83087_5791_1_1289 (ec83087_5791_1_2063 p) (ec83087_5791_1_2921 p))) (ec83087_5791_1_2947 p ec83087_5791_1_280 ec83087_5791_1_780 (nat_lit 7) (ec83087_5791_1_4744 p)) ec83087_5791_1_4927))) (ec83087_5791_1_5838 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5950 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_1999 (ec83087_5791_1_4992 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_1999 (ec83087_5791_1_2103 p) (ec83087_5791_1_4992 p m ν t) (ec83087_5791_1_5858 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5952 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_2103 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2331 ec83087_5791_1_1999) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5186 p m ν t ec83087_5791_1_1999 (ec83087_5791_1_2103 p) (ec83087_5791_1_4992 p m ν t) (ec83087_5791_1_5858 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5966 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1977 (ec83087_5791_1_5042 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1977 (ec83087_5791_1_2103 p) (ec83087_5791_1_5042 p m ν t) (ec83087_5791_1_5872 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5967 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_2103 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_1977) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_1977 (ec83087_5791_1_2103 p) (ec83087_5791_1_5042 p m ν t) (ec83087_5791_1_5872 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5988 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), @LT.lt Real Real.instLT (ec83087_5791_1_1439 p) (ec83087_5791_1_1549 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1856 ec83087_5791_1_2567) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4663 p m t (ec83087_5791_1_1439 p) (ec83087_5791_1_1549 p) ec83087_5791_1_1856 ec83087_5791_1_2567 (ec83087_5791_1_4660 p m t (ec83087_5791_1_1381 p) ec83087_5791_1_1814 (nat_lit 65536) (ec83087_5791_1_4654 p m t ec83087_5791_1_1031 (ec83087_5791_1_1381 p) (ec83087_5791_1_3827 p) (ec83087_5791_1_5375 p m t))) (ec83087_5791_1_5711 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5990 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1856 ec83087_5791_1_2567) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_5988 p m t (ec83087_5791_1_1705 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5999 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_1576 (ec83087_5791_1_1379 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) (Nat.add ec83087_5791_1_2065 ec83087_5791_1_1996) ec83087_5791_1_1576 (ec83087_5791_1_1379 p) (Nat.add ec83087_5791_1_1044 ec83087_5791_1_1267) (ec83087_5791_1_722 ec83087_5791_1_170) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5791_1_2916 p) ec83087_5791_1_465 ec83087_5791_1_1323 ec83087_5791_1_1044 ec83087_5791_1_1267 (ec83087_5791_1_2930 p ec83087_5791_1_136 ec83087_5791_1_465 ec83087_5791_1_860 (ec83087_5791_1_4551 p)) (ec83087_5791_1_2947 p ec83087_5791_1_1289 ec83087_5791_1_1201 (nat_lit 64) (ec83087_5791_1_2930 p ec83087_5791_1_388 ec83087_5791_1_1289 (ec83087_5791_1_2063 p) (ec83087_5791_1_2921 p)))) (ec83087_5791_1_2928 p ec83087_5791_1_170 (ec83087_5791_1_1379 p) ec83087_5791_1_1385 (ec83087_5791_1_4268 p)) (nat_lit 639) ((by decide +kernel)) (ec83087_5791_1_5940 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6016 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.mul (Nat.succ (nat_lit 131071999)) ec83087_5791_1_3291) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4665 p m t ec83087_5791_1_3291 Bool.true (nat_lit 131071999) (ec83087_5791_1_5990 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6036 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (ec83087_5791_1_2054 p) ec83087_5791_1_2626 → @Eq Real (ec83087_5791_1_2103 p) (ec83087_5791_1_2054 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3232 ec83087_5791_1_2626) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5199 p m ν t (ec83087_5791_1_2103 p) (ec83087_5791_1_2054 p) ec83087_5791_1_3232 ec83087_5791_1_2626 (ec83087_5791_1_5952 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6042 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) ec83087_5791_1_2487 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_3322 ec83087_5791_1_2487) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4664 p m t ec83087_5791_1_3322 ec83087_5791_1_2487 Bool.true Bool.true (ec83087_5791_1_6016 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6045 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_2054 p) ec83087_5791_1_2643 → @Eq Real (ec83087_5791_1_2103 p) (ec83087_5791_1_2054 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3231 ec83087_5791_1_2643) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5209 p m ν t (ec83087_5791_1_2103 p) (ec83087_5791_1_2054 p) ec83087_5791_1_3231 ec83087_5791_1_2643 (ec83087_5791_1_5967 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6058 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_1932 (ec83087_5791_1_4962 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_1932 (ec83087_5791_1_1972 p) (ec83087_5791_1_4962 p m ν t) (ec83087_5791_1_5950 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6060 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_5791_1_1316 p) ec83087_5791_1_534 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_5791_1_1316 p) ec83087_5791_1_534) (ec83087_5791_1_1379 p) ec83087_5791_1_1576 (ec83087_5791_1_303 (ec83087_5791_1_1316 p) ec83087_5791_1_280 ((ec83087_5791_1_1182 p).1 (ec83087_5791_1_5139 p))) (ec83087_5791_1_5999 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_1316 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec83087_5791_1_1316 p) ec83087_5791_1_534 (ec83087_5791_1_6060 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6076 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1960 (ec83087_5791_1_4974 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1960 (ec83087_5791_1_1972 p) (ec83087_5791_1_4974 p m ν t) (ec83087_5791_1_5966 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6095 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2303 (ec83087_5791_1_5171 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2303 (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_5171 p m ν t) (ec83087_5791_1_5935 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6096 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_2462 m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_2303) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_2303 (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_5171 p m ν t) (ec83087_5791_1_5935 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6097 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_2462 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_2303) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_2303 (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_5171 p m ν t) (ec83087_5791_1_5935 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6178 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_1905 (ec83087_5791_1_4901 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_1905 (ec83087_5791_1_3169 p) (ec83087_5791_1_4901 p m ν t) (ec83087_5791_1_6058 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1891 (ec83087_5791_1_4907 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1891 (ec83087_5791_1_3169 p) (ec83087_5791_1_4907 p m ν t) (ec83087_5791_1_6076 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6216 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_2715 ec83087_5791_1_2832) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_5676 p m t (ec83087_5791_1_5581 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (ec83087_5791_1_2367 m ν t) ec83087_5791_1_4298 → @Eq Real (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_2367 m ν t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3564 ec83087_5791_1_4298) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5321 p m ν t (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_2367 m ν t) ec83087_5791_1_3564 ec83087_5791_1_4298 (ec83087_5791_1_6096 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6229 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1652 ec83087_5791_1_2491) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_5517 p m t (ec83087_5791_1_5774 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2278 (ec83087_5791_1_5155 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2278 (ec83087_5791_1_2103 p) (ec83087_5791_1_5155 p m ν t) (ec83087_5791_1_6095 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_1862 (ec83087_5791_1_4890 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_1862 (ec83087_5791_1_362 p) (ec83087_5791_1_4890 p m ν t) (ec83087_5791_1_6178 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1880 (ec83087_5791_1_4896 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1880 (ec83087_5791_1_362 p) (ec83087_5791_1_4896 p m ν t) (ec83087_5791_1_6195 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (ec83087_5791_1_262 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 ec83087_5791_1_1827) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5190 p m ν t ec83087_5791_1_1827 (ec83087_5791_1_262 m) (ec83087_5791_1_4879 p m ν t) (ec83087_5791_1_6293 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_1827 (ec83087_5791_1_4879 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_1827 (ec83087_5791_1_262 m) (ec83087_5791_1_4879 p m ν t) (ec83087_5791_1_6293 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_2485 ec83087_5791_1_2749) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_5783 p m t (ec83087_5791_1_5643 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1820 (ec83087_5791_1_4884 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1820 (ec83087_5791_1_262 m) (ec83087_5791_1_4884 p m ν t) (ec83087_5791_1_6312 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (ec83087_5791_1_262 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_1820) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_1820 (ec83087_5791_1_262 m) (ec83087_5791_1_4884 p m ν t) (ec83087_5791_1_6312 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2231 (ec83087_5791_1_5144 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2231 (ec83087_5791_1_1972 p) (ec83087_5791_1_5144 p m ν t) (ec83087_5791_1_6274 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) ec83087_5791_1_4016 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_3728 ec83087_5791_1_4016) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4664 p m t ec83087_5791_1_3728 ec83087_5791_1_4016 Bool.false Bool.false (ec83087_5791_1_6417 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_1345 ec83087_5791_1_2518 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_262 m) ec83087_5791_1_1345) (Nat.add ec83087_5791_1_3117 ec83087_5791_1_2518) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5215 p m ν t (ec83087_5791_1_262 m) ec83087_5791_1_1345 ec83087_5791_1_3117 ec83087_5791_1_2518 (ec83087_5791_1_6435 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (ec83087_5791_1_157 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 ec83087_5791_1_1770) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5190 p m ν t ec83087_5791_1_1770 (ec83087_5791_1_157 p) (ec83087_5791_1_4861 p m ν t) (ec83087_5791_1_6409 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_157 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2331 ec83087_5791_1_1770) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5186 p m ν t ec83087_5791_1_1770 (ec83087_5791_1_157 p) (ec83087_5791_1_4861 p m ν t) (ec83087_5791_1_6409 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_1770 (ec83087_5791_1_4861 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_1770 (ec83087_5791_1_157 p) (ec83087_5791_1_4861 p m ν t) (ec83087_5791_1_6409 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1765 (ec83087_5791_1_4870 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1765 (ec83087_5791_1_157 p) (ec83087_5791_1_4870 p m ν t) (ec83087_5791_1_6434 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_157 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_1765) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_1765 (ec83087_5791_1_157 p) (ec83087_5791_1_4870 p m ν t) (ec83087_5791_1_6434 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2205 (ec83087_5791_1_5113 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2205 (ec83087_5791_1_3169 p) (ec83087_5791_1_5113 p m ν t) (ec83087_5791_1_6438 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 150) (ec83087_5791_1_157 p))) (Nat.mul (nat_lit 150) ec83087_5791_1_3089) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5193 p m ν t (ec83087_5791_1_157 p) ec83087_5791_1_3089 (nat_lit 150) (ec83087_5791_1_6502 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec83087_5791_1_157 p)) (Nat.mul (nat_lit 20) ec83087_5791_1_3096) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5226 p m ν t (nat_lit 20) (ec83087_5791_1_6501 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 150) (ec83087_5791_1_157 p))) (Nat.mul (nat_lit 150) ec83087_5791_1_3084) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5211 p m ν t (ec83087_5791_1_157 p) ec83087_5791_1_3084 (nat_lit 150) (ec83087_5791_1_6519 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1315 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2331 ec83087_5791_1_1730) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5186 p m ν t ec83087_5791_1_1730 (ec83087_5791_1_1315 p) (ec83087_5791_1_4835 p m ν t) (ec83087_5791_1_6503 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_1730 (ec83087_5791_1_4835 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_1730 (ec83087_5791_1_1315 p) (ec83087_5791_1_4835 p m ν t) (ec83087_5791_1_6503 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1315 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_1712) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_1712 (ec83087_5791_1_1315 p) (ec83087_5791_1_4845 p m ν t) (ec83087_5791_1_6518 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1712 (ec83087_5791_1_4845 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1712 (ec83087_5791_1_1315 p) (ec83087_5791_1_4845 p m ν t) (ec83087_5791_1_6518 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (ec83087_5791_1_1308 p) ec83087_5791_1_3408 → @Eq Real (ec83087_5791_1_1308 p) (ec83087_5791_1_282 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3106 ec83087_5791_1_3408) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5200 p m ν t (ec83087_5791_1_282 p) (ec83087_5791_1_1308 p) ec83087_5791_1_3106 ec83087_5791_1_3408 (ec83087_5791_1_6544 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_1308 p) ec83087_5791_1_3386 → @Eq Real (ec83087_5791_1_1308 p) (ec83087_5791_1_282 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3125 ec83087_5791_1_3386) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5212 p m ν t (ec83087_5791_1_282 p) (ec83087_5791_1_1308 p) ec83087_5791_1_3125 ec83087_5791_1_3386 (ec83087_5791_1_6561 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (ec83087_5791_1_1417 p) ec83087_5791_1_3021 → @Eq Real (ec83087_5791_1_1417 p) (ec83087_5791_1_1315 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3065 ec83087_5791_1_3021) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5200 p m ν t (ec83087_5791_1_1315 p) (ec83087_5791_1_1417 p) ec83087_5791_1_3065 ec83087_5791_1_3021 (ec83087_5791_1_6563 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_1682 (ec83087_5791_1_4790 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_1682 (ec83087_5791_1_1417 p) (ec83087_5791_1_4790 p m ν t) (ec83087_5791_1_6565 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (ec83087_5791_1_1417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 ec83087_5791_1_1682) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5190 p m ν t ec83087_5791_1_1682 (ec83087_5791_1_1417 p) (ec83087_5791_1_4790 p m ν t) (ec83087_5791_1_6565 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_3009 ec83087_5791_1_3842) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_5525 p m t (ec83087_5791_1_6216 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_1417 p) ec83087_5791_1_3024 → @Eq Real (ec83087_5791_1_1417 p) (ec83087_5791_1_1315 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3078 ec83087_5791_1_3024) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5212 p m ν t (ec83087_5791_1_1315 p) (ec83087_5791_1_1417 p) ec83087_5791_1_3078 ec83087_5791_1_3024 (ec83087_5791_1_6581 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2119 (ec83087_5791_1_5084 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2119 (ec83087_5791_1_362 p) (ec83087_5791_1_5084 p m ν t) (ec83087_5791_1_6541 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (ec83087_5791_1_1417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_1659) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_1659 (ec83087_5791_1_1417 p) (ec83087_5791_1_4815 p m ν t) (ec83087_5791_1_6582 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1659 (ec83087_5791_1_4815 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1659 (ec83087_5791_1_1417 p) (ec83087_5791_1_4815 p m ν t) (ec83087_5791_1_6582 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) ec83087_5791_1_4601 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_4274 ec83087_5791_1_4601) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4664 p m t ec83087_5791_1_4274 ec83087_5791_1_4601 Bool.false Bool.true (ec83087_5791_1_6614 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_1636 (ec83087_5791_1_4747 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_1636 (ec83087_5791_1_1316 p) (ec83087_5791_1_4747 p m ν t) (ec83087_5791_1_6610 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1316 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2331 ec83087_5791_1_1636) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5186 p m ν t ec83087_5791_1_1636 (ec83087_5791_1_1316 p) (ec83087_5791_1_4747 p m ν t) (ec83087_5791_1_6610 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6660 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (ec83087_5791_1_1316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 ec83087_5791_1_1636) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5190 p m ν t ec83087_5791_1_1636 (ec83087_5791_1_1316 p) (ec83087_5791_1_4747 p m ν t) (ec83087_5791_1_6610 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1316 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_1639) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_1639 (ec83087_5791_1_1316 p) (ec83087_5791_1_4767 p m ν t) (ec83087_5791_1_6632 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1639 (ec83087_5791_1_4767 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1639 (ec83087_5791_1_1316 p) (ec83087_5791_1_4767 p m ν t) (ec83087_5791_1_6632 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_262 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_2087) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_2087 (ec83087_5791_1_262 m) (ec83087_5791_1_5071 p m ν t) (ec83087_5791_1_6628 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2087 (ec83087_5791_1_5071 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2087 (ec83087_5791_1_262 m) (ec83087_5791_1_5071 p m ν t) (ec83087_5791_1_6628 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6707 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_1596 ec83087_5791_1_1634) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_5775 p m t (ec83087_5791_1_6062 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1308 p) (ec83087_5791_1_282 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3106 ec83087_5791_1_3408) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6591 p m ν t (ec83087_5791_1_5190 p m ν t ec83087_5791_1_2266 (ec83087_5791_1_1308 p) (ec83087_5791_1_5172 p m ν t) (ec83087_5791_1_5188 p m ν t))

omit fit hP hm hL in
private theorem ec83087_5791_1_6715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3106 ec83087_5791_1_3408) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6711 p m ν t (ec83087_5791_1_1103 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_451 ec83087_5791_1_2397 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1316 p) ec83087_5791_1_451) (Nat.add ec83087_5791_1_3003 ec83087_5791_1_2397) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5194 p m ν t (ec83087_5791_1_1316 p) ec83087_5791_1_451 ec83087_5791_1_3003 ec83087_5791_1_2397 (ec83087_5791_1_6660 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (ec83087_5791_1_1418 p) ec83087_5791_1_2940 → @Eq Real (ec83087_5791_1_1418 p) (ec83087_5791_1_1316 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2997 ec83087_5791_1_2940) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5200 p m ν t (ec83087_5791_1_1316 p) (ec83087_5791_1_1418 p) ec83087_5791_1_2997 ec83087_5791_1_2940 (ec83087_5791_1_6659 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.mul (Nat.succ (nat_lit 85899345919999999)) ec83087_5791_1_2403) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4665 p m t ec83087_5791_1_2403 Bool.true (nat_lit 85899345919999999) (ec83087_5791_1_6707 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_1588 (ec83087_5791_1_4728 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_1588 (ec83087_5791_1_289 ν) (ec83087_5791_1_4728 p m t) (ec83087_5791_1_6658 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_289 ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2331 ec83087_5791_1_1588) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5186 p m ν t ec83087_5791_1_1588 (ec83087_5791_1_289 ν) (ec83087_5791_1_4728 p m t) (ec83087_5791_1_6658 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (ec83087_5791_1_289 ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 ec83087_5791_1_1588) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5190 p m ν t ec83087_5791_1_1588 (ec83087_5791_1_289 ν) (ec83087_5791_1_4728 p m t) (ec83087_5791_1_6658 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6736 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1308 p) (ec83087_5791_1_282 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3125 ec83087_5791_1_3386) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6604 p m ν t (ec83087_5791_1_5205 p m ν t ec83087_5791_1_2267 (ec83087_5791_1_1308 p) (ec83087_5791_1_5175 p m ν t) (ec83087_5791_1_5202 p m ν t))

omit fit hP hm hL in
private theorem ec83087_5791_1_6737 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3125 ec83087_5791_1_3386) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6736 p m ν t (ec83087_5791_1_1103 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6740 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_1418 p) ec83087_5791_1_2942 → @Eq Real (ec83087_5791_1_1418 p) (ec83087_5791_1_1316 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3005 ec83087_5791_1_2942) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5212 p m ν t (ec83087_5791_1_1316 p) (ec83087_5791_1_1418 p) ec83087_5791_1_3005 ec83087_5791_1_2942 (ec83087_5791_1_6686 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1602 (ec83087_5791_1_4742 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1602 (ec83087_5791_1_289 ν) (ec83087_5791_1_4742 p m t) (ec83087_5791_1_6687 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6744 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_289 ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_1602) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_1602 (ec83087_5791_1_289 ν) (ec83087_5791_1_4742 p m t) (ec83087_5791_1_6687 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (ec83087_5791_1_289 ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_1602) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_1602 (ec83087_5791_1_289 ν) (ec83087_5791_1_4742 p m t) (ec83087_5791_1_6687 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6764 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_5791_1_4120) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5196 p m ν t ec83087_5791_1_4120 Bool.false (nat_lit 9830399) (ec83087_5791_1_6715 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (ec83087_5791_1_1963 m t) ec83087_5791_1_2815 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_289 ν) (ec83087_5791_1_1963 m t)) (Nat.add ec83087_5791_1_2984 ec83087_5791_1_2815) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5194 p m ν t (ec83087_5791_1_289 ν) (ec83087_5791_1_1963 m t) ec83087_5791_1_2984 ec83087_5791_1_2815 (ec83087_5791_1_6735 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (ec83087_5791_1_1928 p) ec83087_5791_1_3295 → @LE.le Real Real.instLE (ec83087_5791_1_289 ν) (ec83087_5791_1_1928 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2973 ec83087_5791_1_3295) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5197 p m ν t (ec83087_5791_1_289 ν) (ec83087_5791_1_1928 p) ec83087_5791_1_2973 ec83087_5791_1_3295 (ec83087_5791_1_6734 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6776 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ (nat_lit 644245094399)) ec83087_5791_1_4123) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t ec83087_5791_1_4123 Bool.false (nat_lit 644245094399) (ec83087_5791_1_6737 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_1558 (ec83087_5791_1_4685 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_1558 (ec83087_5791_1_1418 p) (ec83087_5791_1_4685 p m t) (ec83087_5791_1_6733 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (ec83087_5791_1_1418 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 ec83087_5791_1_1558) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5190 p m ν t ec83087_5791_1_1558 (ec83087_5791_1_1418 p) (ec83087_5791_1_4685 p m t) (ec83087_5791_1_6733 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6787 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_2034 (ec83087_5791_1_5047 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_2034 (ec83087_5791_1_157 p) (ec83087_5791_1_5047 p m ν t) (ec83087_5791_1_6700 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6789 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_1963 m t) ec83087_5791_1_2811 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_289 ν) (ec83087_5791_1_1963 m t)) (Nat.add ec83087_5791_1_2977 ec83087_5791_1_2811) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5215 p m ν t (ec83087_5791_1_289 ν) (ec83087_5791_1_1963 m t) ec83087_5791_1_2977 ec83087_5791_1_2811 (ec83087_5791_1_6745 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_3622 ec83087_5791_1_3147) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_5761 p m t (ec83087_5791_1_6229 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6791 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_1928 p) ec83087_5791_1_3285 → @LE.le Real Real.instLE (ec83087_5791_1_289 ν) (ec83087_5791_1_1928 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2986 ec83087_5791_1_3285) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5216 p m ν t (ec83087_5791_1_289 ν) (ec83087_5791_1_1928 p) ec83087_5791_1_2986 ec83087_5791_1_3285 (ec83087_5791_1_6744 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (ec83087_5791_1_1418 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_1562) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_1562 (ec83087_5791_1_1418 p) (ec83087_5791_1_4710 p m t) (ec83087_5791_1_6743 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6801 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1562 (ec83087_5791_1_4710 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1562 (ec83087_5791_1_1418 p) (ec83087_5791_1_4710 p m t) (ec83087_5791_1_6743 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_3768 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_4133 ec83087_5791_1_3768) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5192 p m ν t ec83087_5791_1_4133 ec83087_5791_1_3768 Bool.false Bool.false (ec83087_5791_1_6764 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) ec83087_5791_1_4457 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_4213 ec83087_5791_1_4457) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4664 p m t ec83087_5791_1_4213 ec83087_5791_1_4457 Bool.true Bool.false (ec83087_5791_1_6790 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6830 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_1496 (ec83087_5791_1_4632 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_1496 (ec83087_5791_1_1301 p) (ec83087_5791_1_4632 p m t) (ec83087_5791_1_6777 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6831 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (ec83087_5791_1_1301 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 ec83087_5791_1_1496) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5190 p m ν t ec83087_5791_1_1496 (ec83087_5791_1_1301 p) (ec83087_5791_1_4632 p m t) (ec83087_5791_1_6777 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6848 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_262 m)) (Nat.add ec83087_5791_1_3302 ec83087_5791_1_3136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5696 p m ν t (ec83087_5791_1_6407 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6857 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (ec83087_5791_1_1301 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_1500) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_1500 (ec83087_5791_1_1301 p) (ec83087_5791_1_4644 p m t) (ec83087_5791_1_6801 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1500 (ec83087_5791_1_4644 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1500 (ec83087_5791_1_1301 p) (ec83087_5791_1_4644 p m t) (ec83087_5791_1_6801 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6869 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_262 m)) (Nat.add ec83087_5791_1_3304 ec83087_5791_1_3117) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5698 p m ν t (ec83087_5791_1_6435 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6873 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1980 (ec83087_5791_1_4976 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1980 (ec83087_5791_1_1315 p) (ec83087_5791_1_4976 p m ν t) (ec83087_5791_1_6787 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6889 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1301 p))) ec83087_5791_1_2907 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5191 p m ν t (ec83087_5791_1_1301 p) ec83087_5791_1_2907 (ec83087_5791_1_6831 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6894 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) ec83087_5791_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 ec83087_5791_1_1454) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5190 p m ν t ec83087_5791_1_1454 ec83087_5791_1_142 (ec83087_5791_1_4609 p m t) (ec83087_5791_1_6830 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6896 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_1454 (ec83087_5791_1_4609 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_1454 ec83087_5791_1_142 (ec83087_5791_1_4609 p m t) (ec83087_5791_1_6830 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6909 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1301 p))) ec83087_5791_1_2900 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5208 p m ν t (ec83087_5791_1_1301 p) ec83087_5791_1_2900 (ec83087_5791_1_6857 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6911 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_142) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_1446) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_1446 ec83087_5791_1_142 (ec83087_5791_1_4627 p m t) (ec83087_5791_1_6858 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6912 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) ec83087_5791_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_1446) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_1446 ec83087_5791_1_142 (ec83087_5791_1_4627 p m t) (ec83087_5791_1_6858 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6913 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1446 (ec83087_5791_1_4627 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1446 ec83087_5791_1_142 (ec83087_5791_1_4627 p m t) (ec83087_5791_1_6858 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6919 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_3728 ec83087_5791_1_4016) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_6446 p m t (ec83087_5791_1_5765 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6929 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (ec83087_5791_1_1383 p) ec83087_5791_1_2795 → @Eq Real (ec83087_5791_1_1383 p) (ec83087_5791_1_1320 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2907 ec83087_5791_1_2795) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5200 p m ν t (ec83087_5791_1_1320 p) (ec83087_5791_1_1383 p) ec83087_5791_1_2907 ec83087_5791_1_2795 (ec83087_5791_1_6889 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6933 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) ec83087_5791_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 ec83087_5791_1_1415) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5190 p m ν t ec83087_5791_1_1415 ec83087_5791_1_146 (ec83087_5791_1_4572 p m t) (ec83087_5791_1_6896 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6934 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_1415 (ec83087_5791_1_4572 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_1415 ec83087_5791_1_146 (ec83087_5791_1_4572 p m t) (ec83087_5791_1_6896 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6935 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_146) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2331 ec83087_5791_1_1415) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5186 p m ν t ec83087_5791_1_1415 ec83087_5791_1_146 (ec83087_5791_1_4572 p m t) (ec83087_5791_1_6896 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6942 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_1383 p) ec83087_5791_1_2771 → @Eq Real (ec83087_5791_1_1383 p) (ec83087_5791_1_1320 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2900 ec83087_5791_1_2771) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5212 p m ν t (ec83087_5791_1_1320 p) (ec83087_5791_1_1383 p) ec83087_5791_1_2900 ec83087_5791_1_2771 (ec83087_5791_1_6909 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6945 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1955 (ec83087_5791_1_4959 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1955 (ec83087_5791_1_1526 m) (ec83087_5791_1_4959 p m ν t) (ec83087_5791_1_6873 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6947 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5791_1_142)) (Nat.mul (nat_lit 256) ec83087_5791_1_2880) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5211 p m ν t ec83087_5791_1_142 ec83087_5791_1_2880 (nat_lit 256) (ec83087_5791_1_6911 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6950 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_146) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_1407) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_1407 ec83087_5791_1_146 (ec83087_5791_1_4603 p m t) (ec83087_5791_1_6913 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6951 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) ec83087_5791_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_1407) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_1407 ec83087_5791_1_146 (ec83087_5791_1_4603 p m t) (ec83087_5791_1_6913 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6952 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1407 (ec83087_5791_1_4603 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1407 ec83087_5791_1_146 (ec83087_5791_1_4603 p m t) (ec83087_5791_1_6913 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6960 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_5791_1_146) (Nat.mul (nat_lit 2) ec83087_5791_1_2852) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5201 p m ν t ec83087_5791_1_146 ec83087_5791_1_2852 (nat_lit 2) (ec83087_5791_1_6933 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6967 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_1289 ec83087_5791_1_2414 → @Eq Real ec83087_5791_1_146 ec83087_5791_1_1289 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2839 ec83087_5791_1_2414) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5199 p m ν t ec83087_5791_1_146 ec83087_5791_1_1289 ec83087_5791_1_2839 ec83087_5791_1_2414 (ec83087_5791_1_6935 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6968 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_1368 (ec83087_5791_1_4437 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_1368 (ec83087_5791_1_1963 m t) (ec83087_5791_1_4437 p) (ec83087_5791_1_6934 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (ec83087_5791_1_1963 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 ec83087_5791_1_1368) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5190 p m ν t ec83087_5791_1_1368 (ec83087_5791_1_1963 m t) (ec83087_5791_1_4437 p) (ec83087_5791_1_6934 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6970 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1963 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2331 ec83087_5791_1_1368) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5186 p m ν t ec83087_5791_1_1368 (ec83087_5791_1_1963 m t) (ec83087_5791_1_4437 p) (ec83087_5791_1_6934 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6971 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_1321 ec83087_5791_1_2497 → @LE.le Real Real.instLE ec83087_5791_1_266 ec83087_5791_1_1321 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2902 ec83087_5791_1_2497) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5216 p m ν t ec83087_5791_1_266 ec83087_5791_1_1321 ec83087_5791_1_2902 ec83087_5791_1_2497 (ec83087_5791_1_6947 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6979 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_5791_1_146) (Nat.mul (nat_lit 2) ec83087_5791_1_2850) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5210 p m ν t ec83087_5791_1_146 ec83087_5791_1_2850 (nat_lit 2) (ec83087_5791_1_6951 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6983 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_1289 ec83087_5791_1_2479 → @Eq Real ec83087_5791_1_146 ec83087_5791_1_1289 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2837 ec83087_5791_1_2479) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5209 p m ν t ec83087_5791_1_146 ec83087_5791_1_1289 ec83087_5791_1_2837 ec83087_5791_1_2479 (ec83087_5791_1_6950 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6988 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (ec83087_5791_1_1963 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_1343) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_1343 (ec83087_5791_1_1963 m t) (ec83087_5791_1_4500 p m t) (ec83087_5791_1_6952 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_6990 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1343 (ec83087_5791_1_4500 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1343 (ec83087_5791_1_1963 m t) (ec83087_5791_1_4500 p m t) (ec83087_5791_1_6952 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7003 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1912 (ec83087_5791_1_4919 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1912 (ec83087_5791_1_1417 p) (ec83087_5791_1_4919 p m ν t) (ec83087_5791_1_6945 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7005 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_142 ec83087_5791_1_2868 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_311 ec83087_5791_1_142) (Nat.add ec83087_5791_1_2865 ec83087_5791_1_2868) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5194 p m ν t ec83087_5791_1_311 ec83087_5791_1_142 ec83087_5791_1_2865 ec83087_5791_1_2868 (ec83087_5791_1_6960 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7013 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1305 p) ec83087_5791_1_1365) ec83087_5791_1_3722 → @LE.le Real Real.instLE (ec83087_5791_1_1963 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1305 p) ec83087_5791_1_1365) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2831 ec83087_5791_1_3722) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5197 p m ν t (ec83087_5791_1_1963 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1305 p) ec83087_5791_1_1365) ec83087_5791_1_2831 ec83087_5791_1_3722 (ec83087_5791_1_6970 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7014 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1383 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2331 ec83087_5791_1_1309) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5186 p m ν t ec83087_5791_1_1309 (ec83087_5791_1_1383 p) (ec83087_5791_1_4360 p) (ec83087_5791_1_6968 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7015 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (ec83087_5791_1_1383 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 ec83087_5791_1_1309) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5190 p m ν t ec83087_5791_1_1309 (ec83087_5791_1_1383 p) (ec83087_5791_1_4360 p) (ec83087_5791_1_6968 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7016 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_1309 (ec83087_5791_1_4360 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_1309 (ec83087_5791_1_1383 p) (ec83087_5791_1_4360 p) (ec83087_5791_1_6968 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7018 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_142 ec83087_5791_1_2881 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_311 ec83087_5791_1_142) (Nat.add ec83087_5791_1_2862 ec83087_5791_1_2881) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5215 p m ν t ec83087_5791_1_311 ec83087_5791_1_142 ec83087_5791_1_2862 ec83087_5791_1_2881 (ec83087_5791_1_6979 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7026 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1287 (ec83087_5791_1_4366 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1287 (ec83087_5791_1_1889 m t) (ec83087_5791_1_4366 p) (ec83087_5791_1_6990 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7027 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1889 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_1287) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_1287 (ec83087_5791_1_1889 m t) (ec83087_5791_1_4366 p) (ec83087_5791_1_6990 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7045 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (ec83087_5791_1_1672 p) ec83087_5791_1_3326 → @Eq Real (ec83087_5791_1_1672 p) (ec83087_5791_1_1383 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2802 ec83087_5791_1_3326) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5200 p m ν t (ec83087_5791_1_1383 p) (ec83087_5791_1_1672 p) ec83087_5791_1_2802 ec83087_5791_1_3326 (ec83087_5791_1_7014 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7046 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_1274 (ec83087_5791_1_4246 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_1274 (ec83087_5791_1_1305 p) (ec83087_5791_1_4246 p) (ec83087_5791_1_7016 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7047 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (ec83087_5791_1_1305 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 ec83087_5791_1_1274) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5190 p m ν t ec83087_5791_1_1274 (ec83087_5791_1_1305 p) (ec83087_5791_1_4246 p) (ec83087_5791_1_7016 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7048 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1305 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2331 ec83087_5791_1_1274) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5186 p m ν t ec83087_5791_1_1274 (ec83087_5791_1_1305 p) (ec83087_5791_1_4246 p) (ec83087_5791_1_7016 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7066 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1866 (ec83087_5791_1_4902 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1866 (ec83087_5791_1_1316 p) (ec83087_5791_1_4902 p m ν t) (ec83087_5791_1_7003 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7076 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1252 (ec83087_5791_1_4252 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1252 (ec83087_5791_1_1383 p) (ec83087_5791_1_4252 p) (ec83087_5791_1_7026 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7077 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1383 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_1252) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_1252 (ec83087_5791_1_1383 p) (ec83087_5791_1_4252 p) (ec83087_5791_1_7026 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7078 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (ec83087_5791_1_1383 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_1252) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_1252 (ec83087_5791_1_1383 p) (ec83087_5791_1_4252 p) (ec83087_5791_1_7026 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7080 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_411 m ec83087_5791_1_1345) ec83087_5791_1_3896 → @LE.le Real Real.instLE (ec83087_5791_1_1889 m t) (ec83087_5791_1_411 m ec83087_5791_1_1345) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2782 ec83087_5791_1_3896) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5216 p m ν t (ec83087_5791_1_1889 m t) (ec83087_5791_1_411 m ec83087_5791_1_1345) ec83087_5791_1_2782 ec83087_5791_1_3896 (ec83087_5791_1_7027 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7086 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_1365 ec83087_5791_1_2452 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1305 p) ec83087_5791_1_1365) (Nat.add ec83087_5791_1_2765 ec83087_5791_1_2452) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5194 p m ν t (ec83087_5791_1_1305 p) ec83087_5791_1_1365 ec83087_5791_1_2765 ec83087_5791_1_2452 (ec83087_5791_1_7047 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7087 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (ec83087_5791_1_284 p) ec83087_5791_1_3137 → @Eq Real (ec83087_5791_1_1305 p) (ec83087_5791_1_284 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2777 ec83087_5791_1_3137) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5199 p m ν t (ec83087_5791_1_1305 p) (ec83087_5791_1_284 p) ec83087_5791_1_2777 ec83087_5791_1_3137 (ec83087_5791_1_7048 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7088 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) ec83087_5791_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 ec83087_5791_1_1199) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5190 p m ν t ec83087_5791_1_1199 ec83087_5791_1_150 (ec83087_5791_1_4167 p) (ec83087_5791_1_7046 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7089 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_150) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2331 ec83087_5791_1_1199) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5186 p m ν t ec83087_5791_1_1199 ec83087_5791_1_150 (ec83087_5791_1_4167 p) (ec83087_5791_1_7046 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7090 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_1199 (ec83087_5791_1_4167 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_1199 ec83087_5791_1_150 (ec83087_5791_1_4167 p) (ec83087_5791_1_7046 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7114 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) ec83087_5791_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_1208) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_1208 ec83087_5791_1_150 (ec83087_5791_1_4166 p) (ec83087_5791_1_7076 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7115 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_150) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_1208) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_1208 ec83087_5791_1_150 (ec83087_5791_1_4166 p) (ec83087_5791_1_7076 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7116 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1208 (ec83087_5791_1_4166 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1208 ec83087_5791_1_150 (ec83087_5791_1_4166 p) (ec83087_5791_1_7076 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7117 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_1672 p) ec83087_5791_1_3336 → @Eq Real (ec83087_5791_1_1672 p) (ec83087_5791_1_1383 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2754 ec83087_5791_1_3336) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5212 p m ν t (ec83087_5791_1_1383 p) (ec83087_5791_1_1672 p) ec83087_5791_1_2754 ec83087_5791_1_3336 (ec83087_5791_1_7077 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7134 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_150)) ec83087_5791_1_2744 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5191 p m ν t ec83087_5791_1_150 ec83087_5791_1_2744 (ec83087_5791_1_7088 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7135 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_289 ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_1828) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_1828 (ec83087_5791_1_289 ν) (ec83087_5791_1_4891 p m t) (ec83087_5791_1_7066 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7136 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_289 ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_1828) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_1828 (ec83087_5791_1_289 ν) (ec83087_5791_1_4891 p m t) (ec83087_5791_1_7066 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7137 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1828 (ec83087_5791_1_4891 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1828 (ec83087_5791_1_289 ν) (ec83087_5791_1_4891 p m t) (ec83087_5791_1_7066 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1382 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2331 ec83087_5791_1_1162) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5186 p m ν t ec83087_5791_1_1162 (ec83087_5791_1_1382 p) (ec83087_5791_1_3990 p) (ec83087_5791_1_7090 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_1162 (ec83087_5791_1_3990 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_1162 (ec83087_5791_1_1382 p) (ec83087_5791_1_3990 p) (ec83087_5791_1_7090 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7147 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_837 ec83087_5791_1_3918 → @Eq Real ec83087_5791_1_150 ec83087_5791_1_837 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2740 ec83087_5791_1_3918) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5199 p m ν t ec83087_5791_1_150 ec83087_5791_1_837 ec83087_5791_1_2740 ec83087_5791_1_3918 (ec83087_5791_1_7089 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7160 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_150)) ec83087_5791_1_2723 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5208 p m ν t ec83087_5791_1_150 ec83087_5791_1_2723 (ec83087_5791_1_7114 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7162 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1382 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_1139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_1139 (ec83087_5791_1_1382 p) (ec83087_5791_1_3987 p) (ec83087_5791_1_7116 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7163 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1139 (ec83087_5791_1_3987 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1139 (ec83087_5791_1_1382 p) (ec83087_5791_1_3987 p) (ec83087_5791_1_7116 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_837 ec83087_5791_1_3915 → @Eq Real ec83087_5791_1_150 ec83087_5791_1_837 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2725 ec83087_5791_1_3915) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5209 p m ν t ec83087_5791_1_150 ec83087_5791_1_837 ec83087_5791_1_2725 ec83087_5791_1_3915 (ec83087_5791_1_7115 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LE.le Real Real.instLE (ec83087_5791_1_289 ν) (ec83087_5791_1_1928 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2973 ec83087_5791_1_3295) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6775 p m ν t (ec83087_5791_1_5740 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (ec83087_5791_1_706 p) ec83087_5791_1_2538 → @Eq Real (ec83087_5791_1_1382 p) (ec83087_5791_1_706 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2689 ec83087_5791_1_2538) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5199 p m ν t (ec83087_5791_1_1382 p) (ec83087_5791_1_706 p) ec83087_5791_1_2689 ec83087_5791_1_2538 (ec83087_5791_1_7144 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (ec83087_5791_1_2035 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 ec83087_5791_1_1034) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5190 p m ν t ec83087_5791_1_1034 (ec83087_5791_1_2035 p) (ec83087_5791_1_3525 p) (ec83087_5791_1_7145 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_2035 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2331 ec83087_5791_1_1034) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5186 p m ν t ec83087_5791_1_1034 (ec83087_5791_1_2035 p) (ec83087_5791_1_3525 p) (ec83087_5791_1_7145 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_1034 (ec83087_5791_1_3525 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_1034 (ec83087_5791_1_2035 p) (ec83087_5791_1_3525 p) (ec83087_5791_1_7145 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LE.le Real Real.instLE (ec83087_5791_1_289 ν) (ec83087_5791_1_1928 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2986 ec83087_5791_1_3285) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6791 p m ν t (ec83087_5791_1_5747 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (ec83087_5791_1_1963 m t) ec83087_5791_1_3128 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_289 ν) (ec83087_5791_1_1963 m t)) (Nat.add ec83087_5791_1_3281 ec83087_5791_1_3128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5313 p m ν t (ec83087_5791_1_289 ν) (ec83087_5791_1_1963 m t) ec83087_5791_1_3281 ec83087_5791_1_3128 (ec83087_5791_1_7136 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7197 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (ec83087_5791_1_1928 p) ec83087_5791_1_3617 → @LE.le Real Real.instLE (ec83087_5791_1_289 ν) (ec83087_5791_1_1928 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3278 ec83087_5791_1_3617) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5318 p m ν t (ec83087_5791_1_289 ν) (ec83087_5791_1_1928 p) ec83087_5791_1_3278 ec83087_5791_1_3617 (ec83087_5791_1_7135 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_262 m)) (Nat.add ec83087_5791_1_3624 ec83087_5791_1_3470) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5892 p m ν t (ec83087_5791_1_6698 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1777 (ec83087_5791_1_4872 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1777 (ec83087_5791_1_1418 p) (ec83087_5791_1_4872 p m t) (ec83087_5791_1_7137 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_706 p) ec83087_5791_1_2543 → @Eq Real (ec83087_5791_1_1382 p) (ec83087_5791_1_706 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2685 ec83087_5791_1_2543) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5209 p m ν t (ec83087_5791_1_1382 p) (ec83087_5791_1_706 p) ec83087_5791_1_2685 ec83087_5791_1_2543 (ec83087_5791_1_7162 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_1063 (ec83087_5791_1_3521 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_1063 (ec83087_5791_1_2035 p) (ec83087_5791_1_3521 p) (ec83087_5791_1_7163 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (ec83087_5791_1_2035 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_1063) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_1063 (ec83087_5791_1_2035 p) (ec83087_5791_1_3521 p) (ec83087_5791_1_7163 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_2035 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_1063) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_1063 (ec83087_5791_1_2035 p) (ec83087_5791_1_3521 p) (ec83087_5791_1_7163 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_905 (ec83087_5791_1_3242 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_905 (ec83087_5791_1_363 p) (ec83087_5791_1_3242 p) (ec83087_5791_1_7187 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_363 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2331 ec83087_5791_1_905) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5186 p m ν t ec83087_5791_1_905 (ec83087_5791_1_363 p) (ec83087_5791_1_3242 p) (ec83087_5791_1_7187 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_363 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_930) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_930 (ec83087_5791_1_363 p) (ec83087_5791_1_3256 p) (ec83087_5791_1_7210 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_930 (ec83087_5791_1_3256 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_930 (ec83087_5791_1_363 p) (ec83087_5791_1_3256 p) (ec83087_5791_1_7210 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_5791_1_363 p))) (Nat.mul (nat_lit 10000) ec83087_5791_1_2603) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5193 p m ν t (ec83087_5791_1_363 p) ec83087_5791_1_2603 (nat_lit 10000) (ec83087_5791_1_7220 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_593 (ec83087_5791_1_2748 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_593 (ec83087_5791_1_1381 p) (ec83087_5791_1_2748 p) (ec83087_5791_1_7219 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (ec83087_5791_1_1381 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 ec83087_5791_1_593) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5190 p m ν t ec83087_5791_1_593 (ec83087_5791_1_1381 p) (ec83087_5791_1_2748 p) (ec83087_5791_1_7219 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1722 (ec83087_5791_1_4847 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1722 (ec83087_5791_1_1301 p) (ec83087_5791_1_4847 p m t) (ec83087_5791_1_7205 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_5791_1_363 p))) (Nat.mul (nat_lit 10000) ec83087_5791_1_2593) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5211 p m ν t (ec83087_5791_1_363 p) ec83087_5791_1_2593 (nat_lit 10000) (ec83087_5791_1_7235 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (ec83087_5791_1_1381 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_616) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_616 (ec83087_5791_1_1381 p) (ec83087_5791_1_2750 p) (ec83087_5791_1_7237 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_616 (ec83087_5791_1_2750 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_616 (ec83087_5791_1_1381 p) (ec83087_5791_1_2750 p) (ec83087_5791_1_7237 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_3322 ec83087_5791_1_2487) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_6042 p m t (ec83087_5791_1_6732 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_416 (ec83087_5791_1_2382 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_416 (ec83087_5791_1_410 p) (ec83087_5791_1_2382 p) (ec83087_5791_1_7248 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_410 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2331 ec83087_5791_1_416) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5186 p m ν t ec83087_5791_1_416 (ec83087_5791_1_410 p) (ec83087_5791_1_2382 p) (ec83087_5791_1_7248 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (ec83087_5791_1_410 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 ec83087_5791_1_416) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5190 p m ν t ec83087_5791_1_416 (ec83087_5791_1_410 p) (ec83087_5791_1_2382 p) (ec83087_5791_1_7248 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (ec83087_5791_1_1381 p) ec83087_5791_1_2552 → @Eq Real (ec83087_5791_1_1381 p) (ec83087_5791_1_605 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2655 ec83087_5791_1_2552) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5200 p m ν t (ec83087_5791_1_605 p) (ec83087_5791_1_1381 p) ec83087_5791_1_2655 ec83087_5791_1_2552 (ec83087_5791_1_7246 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1672 p) (ec83087_5791_1_1383 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2802 ec83087_5791_1_3326) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7045 p m ν t (ec83087_5791_1_5524 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2802 ec83087_5791_1_3326) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7285 p m ν t (ec83087_5791_1_3700 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) ec83087_5791_1_4228 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_3954 ec83087_5791_1_4228) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4664 p m t ec83087_5791_1_3954 ec83087_5791_1_4228 Bool.true Bool.false (ec83087_5791_1_7267 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (ec83087_5791_1_410 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_428) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_428 (ec83087_5791_1_410 p) (ec83087_5791_1_2381 p) (ec83087_5791_1_7262 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_410 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_428) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_428 (ec83087_5791_1_410 p) (ec83087_5791_1_2381 p) (ec83087_5791_1_7262 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_428 (ec83087_5791_1_2381 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_428 (ec83087_5791_1_410 p) (ec83087_5791_1_2381 p) (ec83087_5791_1_7262 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_1381 p) ec83087_5791_1_2558 → @Eq Real (ec83087_5791_1_1381 p) (ec83087_5791_1_605 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2654 ec83087_5791_1_2558) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5212 p m ν t (ec83087_5791_1_605 p) (ec83087_5791_1_1381 p) ec83087_5791_1_2654 ec83087_5791_1_2558 (ec83087_5791_1_7259 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1664 (ec83087_5791_1_4828 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1664 ec83087_5791_1_142 (ec83087_5791_1_4828 p m t) (ec83087_5791_1_7252 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_215 ec83087_5791_1_1674 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_215 (ec83087_5791_1_1379 p) ec83087_5791_1_1674 (ec83087_5791_1_7275 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (ec83087_5791_1_1379 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 ec83087_5791_1_215) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5190 p m ν t ec83087_5791_1_215 (ec83087_5791_1_1379 p) ec83087_5791_1_1674 (ec83087_5791_1_7275 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1379 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2331 ec83087_5791_1_215) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5186 p m ν t ec83087_5791_1_215 (ec83087_5791_1_1379 p) ec83087_5791_1_1674 (ec83087_5791_1_7275 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5791_1_410 p)) (Nat.mul (nat_lit 2) ec83087_5791_1_2520) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5201 p m ν t (ec83087_5791_1_410 p) ec83087_5791_1_2520 (nat_lit 2) (ec83087_5791_1_7277 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_5791_1_410 p))) (Nat.mul (nat_lit 300) ec83087_5791_1_2493) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5193 p m ν t (ec83087_5791_1_410 p) ec83087_5791_1_2493 (nat_lit 300) (ec83087_5791_1_7276 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_2367 m ν t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3255 ec83087_5791_1_4095) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5931 p m ν t (ec83087_5791_1_6848 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_5791_1_4025) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5196 p m ν t ec83087_5791_1_4025 Bool.false (nat_lit 9830399) (ec83087_5791_1_7286 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1601 p) ec83087_5791_1_221)) (Nat.add ec83087_5791_1_3367 ec83087_5791_1_2744) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5470 p m ν t (ec83087_5791_1_7134 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_200 (ec83087_5791_1_1745 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_200 ec83087_5791_1_1289 (ec83087_5791_1_1745 p) (ec83087_5791_1_7293 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) ec83087_5791_1_1289 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_200) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_200 ec83087_5791_1_1289 (ec83087_5791_1_1745 p) (ec83087_5791_1_7293 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_1289) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2316 ec83087_5791_1_200) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5206 p m ν t ec83087_5791_1_200 ec83087_5791_1_1289 (ec83087_5791_1_1745 p) (ec83087_5791_1_7293 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5791_1_410 p)) (Nat.mul (nat_lit 2) ec83087_5791_1_2503) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5210 p m ν t (ec83087_5791_1_410 p) ec83087_5791_1_2503 (nat_lit 2) (ec83087_5791_1_7291 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_5791_1_410 p))) (Nat.mul (nat_lit 300) ec83087_5791_1_2525) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5211 p m ν t (ec83087_5791_1_410 p) ec83087_5791_1_2525 (nat_lit 300) (ec83087_5791_1_7292 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_2367 m ν t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3241 ec83087_5791_1_4091) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5932 p m ν t (ec83087_5791_1_6869 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) ec83087_5791_1_97 ec83087_5791_1_748 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5189 p m ν t ec83087_5791_1_97 ec83087_5791_1_1289 ec83087_5791_1_748 (ec83087_5791_1_7301 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) ec83087_5791_1_1289 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 ec83087_5791_1_97) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5190 p m ν t ec83087_5791_1_97 ec83087_5791_1_1289 ec83087_5791_1_748 (ec83087_5791_1_7301 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_1289) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2331 ec83087_5791_1_97) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5186 p m ν t ec83087_5791_1_97 ec83087_5791_1_1289 ec83087_5791_1_748 (ec83087_5791_1_7301 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1672 p) (ec83087_5791_1_1383 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2754 ec83087_5791_1_3336) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7117 p m ν t (ec83087_5791_1_5531 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5791_1_1379 p))) (Nat.mul (nat_lit 65536) ec83087_5791_1_2470) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5193 p m ν t (ec83087_5791_1_1379 p) ec83087_5791_1_2470 (nat_lit 65536) (ec83087_5791_1_7303 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (ec83087_5791_1_1379 p) ec83087_5791_1_2427 → @Eq Real (ec83087_5791_1_1379 p) (ec83087_5791_1_538 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2549 ec83087_5791_1_2427) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5200 p m ν t (ec83087_5791_1_538 p) (ec83087_5791_1_1379 p) ec83087_5791_1_2549 ec83087_5791_1_2427 (ec83087_5791_1_7305 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2754 ec83087_5791_1_3336) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7347 p m ν t (ec83087_5791_1_3700 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1601 p) ec83087_5791_1_221)) (Nat.add ec83087_5791_1_3371 ec83087_5791_1_2723) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5485 p m ν t (ec83087_5791_1_7160 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1642 (ec83087_5791_1_4805 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1642 ec83087_5791_1_146 (ec83087_5791_1_4805 p m t) (ec83087_5791_1_7299 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) (ec83087_5791_1_1379 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 ec83087_5791_1_121) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t ec83087_5791_1_121 (ec83087_5791_1_1379 p) ec83087_5791_1_749 (ec83087_5791_1_7333 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) ec83087_5791_1_121 ec83087_5791_1_749 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5203 p m ν t ec83087_5791_1_121 (ec83087_5791_1_1379 p) ec83087_5791_1_749 (ec83087_5791_1_7333 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_5791_1_1289) (Nat.mul (nat_lit 406) ec83087_5791_1_2479) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5228 p m ν t (nat_lit 406) (ec83087_5791_1_7334 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_5791_1_1289) (Nat.mul (nat_lit 2) ec83087_5791_1_2479) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5228 p m ν t (nat_lit 2) (ec83087_5791_1_7334 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_5791_1_1289)) (Nat.mul (nat_lit 100) ec83087_5791_1_2453) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5211 p m ν t ec83087_5791_1_1289 ec83087_5791_1_2453 (nat_lit 100) (ec83087_5791_1_7335 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_1379 p) ec83087_5791_1_2395 → @Eq Real (ec83087_5791_1_1379 p) (ec83087_5791_1_538 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2537 ec83087_5791_1_2395) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5212 p m ν t (ec83087_5791_1_538 p) (ec83087_5791_1_1379 p) ec83087_5791_1_2537 ec83087_5791_1_2395 (ec83087_5791_1_7337 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (ec83087_5791_1_2462 m ν t) ec83087_5791_1_3249 → @LT.lt Real Real.instLT (ec83087_5791_1_1715 p) (ec83087_5791_1_2462 m ν t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_4012 ec83087_5791_1_3249) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5198 p m ν t (ec83087_5791_1_1715 p) (ec83087_5791_1_2462 m ν t) ec83087_5791_1_4012 ec83087_5791_1_3249 (ec83087_5791_1_7329 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2331 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5190 p m ν t (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23768448754279301208141808232672993280)) (ec83087_5791_1_7344 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec83087_5791_1_1289) (Nat.mul (nat_lit 1) ec83087_5791_1_2414) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5224 p m ν t (nat_lit 1) (ec83087_5791_1_7345 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_5791_1_1289)) (Nat.mul (nat_lit 100) ec83087_5791_1_2400) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5193 p m ν t ec83087_5791_1_1289 ec83087_5791_1_2400 (nat_lit 100) (ec83087_5791_1_7346 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (ec83087_5791_1_1535 p) ec83087_5791_1_3829 → @LT.lt Real Real.instLT (ec83087_5791_1_1434 p) (ec83087_5791_1_1535 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2495 ec83087_5791_1_3829) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5198 p m ν t (ec83087_5791_1_1434 p) (ec83087_5791_1_1535 p) ec83087_5791_1_2495 ec83087_5791_1_3829 (ec83087_5791_1_7348 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ (nat_lit 644264755199)) ec83087_5791_1_4010) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t ec83087_5791_1_4010 Bool.false (nat_lit 644264755199) (ec83087_5791_1_7350 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (ec83087_5791_1_2462 m ν t) ec83087_5791_1_3250 → @LT.lt Real Real.instLT (ec83087_5791_1_1715 p) (ec83087_5791_1_2462 m ν t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4018 ec83087_5791_1_3250) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5217 p m ν t (ec83087_5791_1_1715 p) (ec83087_5791_1_2462 m ν t) ec83087_5791_1_4018 ec83087_5791_1_3250 (ec83087_5791_1_7352 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2316 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5205 p m ν t (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2180688621548613905737599514169592395304960)) (ec83087_5791_1_7367 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_518 ec83087_5791_1_2402 → @LT.lt Real Real.instLT ec83087_5791_1_1359 ec83087_5791_1_518 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2502 ec83087_5791_1_2402) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5217 p m ν t ec83087_5791_1_1359 ec83087_5791_1_518 ec83087_5791_1_2502 ec83087_5791_1_2402 (ec83087_5791_1_7373 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec83087_5791_1_280) (Nat.mul (nat_lit 70) ec83087_5791_1_2362) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5220 p m ν t (nat_lit 70) (ec83087_5791_1_7389 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_5791_1_280) (Nat.mul (nat_lit 1048576) ec83087_5791_1_2362) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5220 p m ν t (nat_lit 1048576) (ec83087_5791_1_7389 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1584 (ec83087_5791_1_4769 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1584 (ec83087_5791_1_457 t) (ec83087_5791_1_4769 p m t) (ec83087_5791_1_7355 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_457 t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_1584) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_1584 (ec83087_5791_1_457 t) (ec83087_5791_1_4769 p m t) (ec83087_5791_1_7355 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_518 ec83087_5791_1_2410 → @LT.lt Real Real.instLT ec83087_5791_1_1359 ec83087_5791_1_518 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2465 ec83087_5791_1_2410) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5198 p m ν t ec83087_5791_1_1359 ec83087_5791_1_518 ec83087_5791_1_2465 ec83087_5791_1_2410 (ec83087_5791_1_7392 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_4137 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4026 ec83087_5791_1_4137) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5213 p m ν t ec83087_5791_1_4026 ec83087_5791_1_4137 Bool.false Bool.false (ec83087_5791_1_7397 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec83087_5791_1_280) (Nat.mul (nat_lit 70) ec83087_5791_1_2374) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5225 p m ν t (nat_lit 70) (ec83087_5791_1_7405 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add (nat_lit 0) ec83087_5791_1_2362) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5198 p m ν t OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 (nat_lit 0) ec83087_5791_1_2362 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_5187 p m ν t)) (ec83087_5791_1_7389 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add (nat_lit 0) ec83087_5791_1_2362) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7450 p m ν t OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

omit fit hP hm hL in
private theorem ec83087_5791_1_7463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5791_1_457 t))) (Nat.mul (nat_lit 2) ec83087_5791_1_3170) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5320 p m ν t (ec83087_5791_1_457 t) ec83087_5791_1_3170 (nat_lit 2) (ec83087_5791_1_7422 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1551 (ec83087_5791_1_4725 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1551 (ec83087_5791_1_1963 m t) (ec83087_5791_1_4725 p m t) (ec83087_5791_1_7421 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_1963 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_1551) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_1551 (ec83087_5791_1_1963 m t) (ec83087_5791_1_4725 p m t) (ec83087_5791_1_7421 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1963 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_1551) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_1551 (ec83087_5791_1_1963 m t) (ec83087_5791_1_4725 p m t) (ec83087_5791_1_7421 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add (nat_lit 0) ec83087_5791_1_2374) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5217 p m ν t OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 (nat_lit 0) ec83087_5791_1_2374 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_5204 p m ν t)) (ec83087_5791_1_7405 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add (nat_lit 0) ec83087_5791_1_2374) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7474 p m ν t OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

omit fit hP hm hL in
private theorem ec83087_5791_1_7476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_2035 p) (ec83087_5791_1_1721 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3373 ec83087_5791_1_2656) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5647 p m ν t (ec83087_5791_1_7185 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3373 ec83087_5791_1_2656) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7476 p m ν t (ec83087_5791_1_1883 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1417 p) (ec83087_5791_1_1315 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3065 ec83087_5791_1_3021) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6605 p m ν t (ec83087_5791_1_6611 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3065 ec83087_5791_1_3021) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7496 p m ν t (ec83087_5791_1_1377 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.mul (Nat.succ (nat_lit 5942112188569825301068536805357646847)) ec83087_5791_1_2413) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5196 p m ν t ec83087_5791_1_2413 Bool.true (nat_lit 5942112188569825301068536805357646847) (ec83087_5791_1_7451 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_2035 p) (ec83087_5791_1_1721 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3372 ec83087_5791_1_2670) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5654 p m ν t (ec83087_5791_1_7211 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3372 ec83087_5791_1_2670) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7505 p m ν t (ec83087_5791_1_1883 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1417 p) (ec83087_5791_1_1315 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3078 ec83087_5791_1_3024) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6621 p m ν t (ec83087_5791_1_6631 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3078 ec83087_5791_1_3024) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7509 p m ν t (ec83087_5791_1_1377 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ (nat_lit 545172155387153476345688111500895615023615)) ec83087_5791_1_2392) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t ec83087_5791_1_2392 Bool.true (nat_lit 545172155387153476345688111500895615023615) (ec83087_5791_1_7475 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (ec83087_5791_1_1876 m t) ec83087_5791_1_3038 → @LT.lt Real Real.instLT (ec83087_5791_1_729 t) (ec83087_5791_1_1876 m t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3177 ec83087_5791_1_3038) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5319 p m ν t (ec83087_5791_1_729 t) (ec83087_5791_1_1876 m t) ec83087_5791_1_3177 ec83087_5791_1_3038 (ec83087_5791_1_7463 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_5791_1_3992) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5196 p m ν t ec83087_5791_1_3992 Bool.false (nat_lit 9830399) (ec83087_5791_1_7478 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5791_1_1963 m t))) (Nat.mul (nat_lit 65536) ec83087_5791_1_3140) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5320 p m ν t (ec83087_5791_1_1963 m t) ec83087_5791_1_3140 (nat_lit 65536) (ec83087_5791_1_7472 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.mul (Nat.succ (nat_lit 491519999)) ec83087_5791_1_4003) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5196 p m ν t ec83087_5791_1_4003 Bool.false (nat_lit 491519999) (ec83087_5791_1_7497 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_144 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_1507) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_1507 (ec83087_5791_1_144 m) (ec83087_5791_1_4692 p m t) (ec83087_5791_1_7470 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1507 (ec83087_5791_1_4692 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1507 (ec83087_5791_1_144 m) (ec83087_5791_1_4692 p m t) (ec83087_5791_1_7470 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ (nat_lit 644254924799)) ec83087_5791_1_3989) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t ec83087_5791_1_3989 Bool.false (nat_lit 644254924799) (ec83087_5791_1_7506 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ (nat_lit 45095583743999)) ec83087_5791_1_4001) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t ec83087_5791_1_4001 Bool.false (nat_lit 45095583743999) (ec83087_5791_1_7511 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_4259 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_4009 ec83087_5791_1_4259) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5192 p m ν t ec83087_5791_1_4009 ec83087_5791_1_4259 Bool.false Bool.false (ec83087_5791_1_7516 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_3678 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_4019 ec83087_5791_1_3678) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5192 p m ν t ec83087_5791_1_4019 ec83087_5791_1_3678 Bool.false Bool.false (ec83087_5791_1_7525 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (ec83087_5791_1_2100 m t) ec83087_5791_1_3917 → @LT.lt Real Real.instLT (ec83087_5791_1_2002 m t) (ec83087_5791_1_2100 m t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3154 ec83087_5791_1_3917) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5319 p m ν t (ec83087_5791_1_2002 m t) (ec83087_5791_1_2100 m t) ec83087_5791_1_3154 ec83087_5791_1_3917 (ec83087_5791_1_7523 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_5791_1_144 m))) (Nat.mul (nat_lit 4) ec83087_5791_1_3101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5320 p m ν t (ec83087_5791_1_144 m) ec83087_5791_1_3101 (nat_lit 4) (ec83087_5791_1_7540 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1889 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2576 ec83087_5791_1_1463) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5308 p m ν t ec83087_5791_1_1463 (ec83087_5791_1_1889 m t) (ec83087_5791_1_4621 p m t) (ec83087_5791_1_7542 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1463 (ec83087_5791_1_4621 p m t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1463 (ec83087_5791_1_1889 m t) (ec83087_5791_1_4621 p m t) (ec83087_5791_1_7542 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_1889 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_1463) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_1463 (ec83087_5791_1_1889 m t) (ec83087_5791_1_4621 p m t) (ec83087_5791_1_7542 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_3649 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4024 ec83087_5791_1_3649) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5213 p m ν t ec83087_5791_1_4024 ec83087_5791_1_3649 Bool.false Bool.false (ec83087_5791_1_7553 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_451 ec83087_5791_1_2696 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1889 m t) ec83087_5791_1_451) (Nat.add ec83087_5791_1_3063 ec83087_5791_1_2696) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5313 p m ν t (ec83087_5791_1_1889 m t) ec83087_5791_1_451 ec83087_5791_1_3063 ec83087_5791_1_2696 (ec83087_5791_1_7585 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1574 m) ec83087_5791_1_1365) ec83087_5791_1_3884 → @LE.le Real Real.instLE (ec83087_5791_1_1889 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1574 m) ec83087_5791_1_1365) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3062 ec83087_5791_1_3884) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5318 p m ν t (ec83087_5791_1_1889 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1574 m) ec83087_5791_1_1365) ec83087_5791_1_3062 ec83087_5791_1_3884 (ec83087_5791_1_7583 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_1876 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_1426) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_1426 (ec83087_5791_1_1876 m t) (ec83087_5791_1_4527 p m) (ec83087_5791_1_7584 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1426 (ec83087_5791_1_4527 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1426 (ec83087_5791_1_1876 m t) (ec83087_5791_1_4527 p m) (ec83087_5791_1_7584 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LE.le Real Real.instLE (ec83087_5791_1_289 ν) (ec83087_5791_1_1928 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3278 ec83087_5791_1_3617) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7197 p m ν t (ec83087_5791_1_5934 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_2103 p) (ec83087_5791_1_2054 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3232 ec83087_5791_1_2626) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6036 p m ν t (ec83087_5791_1_7186 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3232 ec83087_5791_1_2626) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7645 p m ν t (ec83087_5791_1_2046 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1369 (ec83087_5791_1_4452 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1369 (ec83087_5791_1_1383 p) (ec83087_5791_1_4452 p m) (ec83087_5791_1_7613 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_2103 p) (ec83087_5791_1_2054 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3231 ec83087_5791_1_2643) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6045 p m ν t (ec83087_5791_1_7212 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3231 ec83087_5791_1_2643) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7666 p m ν t (ec83087_5791_1_2046 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7669 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1418 p) (ec83087_5791_1_1316 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2997 ec83087_5791_1_2940) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6718 p m ν t (ec83087_5791_1_6779 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2997 ec83087_5791_1_2940) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7669 p m ν t (ec83087_5791_1_1375 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_5791_1_3953) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5196 p m ν t ec83087_5791_1_3953 Bool.false (nat_lit 9830399) (ec83087_5791_1_7648 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1290 (ec83087_5791_1_4402 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1290 ec83087_5791_1_150 (ec83087_5791_1_4402 p m) (ec83087_5791_1_7655 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) ec83087_5791_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_1290) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_1290 ec83087_5791_1_150 (ec83087_5791_1_4402 p m) (ec83087_5791_1_7655 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7695 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1418 p) (ec83087_5791_1_1316 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3005 ec83087_5791_1_2942) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6740 p m ν t (ec83087_5791_1_6800 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3005 ec83087_5791_1_2942) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7695 p m ν t (ec83087_5791_1_1375 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ (nat_lit 644254924799)) ec83087_5791_1_3951) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t ec83087_5791_1_3951 Bool.false (nat_lit 644254924799) (ec83087_5791_1_7667 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.mul (Nat.succ (nat_lit 322122547199999999)) ec83087_5791_1_3961) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5196 p m ν t ec83087_5791_1_3961 Bool.false (nat_lit 322122547199999999) (ec83087_5791_1_7670 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_2462 m ν t) (ec83087_5791_1_2367 m ν t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3564 ec83087_5791_1_4298) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6221 p m ν t (ec83087_5791_1_7198 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ (nat_lit 29553841762467839999999)) ec83087_5791_1_3963) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t ec83087_5791_1_3963 Bool.false (nat_lit 29553841762467839999999) (ec83087_5791_1_7696 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7724 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_150)) ec83087_5791_1_2979 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5314 p m ν t ec83087_5791_1_150 ec83087_5791_1_2979 (ec83087_5791_1_7685 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1253 (ec83087_5791_1_4328 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1253 (ec83087_5791_1_1382 p) (ec83087_5791_1_4328 p m) (ec83087_5791_1_7683 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LT.lt Real Real.instLT (ec83087_5791_1_1715 p) (ec83087_5791_1_2462 m ν t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_4012 ec83087_5791_1_3249) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7378 p m ν t (ec83087_5791_1_5857 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7754 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LT.lt Real Real.instLT (ec83087_5791_1_1715 p) (ec83087_5791_1_2462 m ν t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4018 ec83087_5791_1_3250) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7403 p m ν t (ec83087_5791_1_5870 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1219 (ec83087_5791_1_4049 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1219 (ec83087_5791_1_2035 p) (ec83087_5791_1_4049 p m) (ec83087_5791_1_7727 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_5791_1_144 m))) (Nat.mul (nat_lit 4) ec83087_5791_1_3101) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (Nat.add ec83087_5791_1_5411 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec83087_5791_1_3101) ec83087_5791_1_3038)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) ec83087_5791_1_5411 s → @LE.le Real Real.instLE (ec83087_5791_1_1876 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_5791_1_144 m)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5513 p m ν t (ec83087_5791_1_7612 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7788 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1305 p) (ec83087_5791_1_284 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2777 ec83087_5791_1_3137) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7087 p m ν t (ec83087_5791_1_6546 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7789 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2777 ec83087_5791_1_3137) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7788 p m ν t (ec83087_5791_1_1106 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7802 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) (ec83087_5791_1_1574 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_1159) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_1159 (ec83087_5791_1_1574 m) (ec83087_5791_1_3839 p) (ec83087_5791_1_7765 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7803 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_1159 (ec83087_5791_1_3839 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_1159 (ec83087_5791_1_1574 m) (ec83087_5791_1_3839 p) (ec83087_5791_1_7765 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7805 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_5791_1_3946) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5196 p m ν t ec83087_5791_1_3946 Bool.false (nat_lit 9830399) (ec83087_5791_1_7789 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_4213 ec83087_5791_1_4457) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_6814 p m t (ec83087_5791_1_6919 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_289 ν) (ec83087_5791_1_1963 m t)) (Nat.add ec83087_5791_1_2984 ec83087_5791_1_2815) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6767 p m ν t (ec83087_5791_1_6969 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_995 (ec83087_5791_1_3682 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_995 (ec83087_5791_1_363 p) (ec83087_5791_1_3682 p) (ec83087_5791_1_7803 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7832 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_1365 ec83087_5791_1_2808 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1574 m) ec83087_5791_1_1365) (Nat.add ec83087_5791_1_2864 ec83087_5791_1_2808) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5313 p m ν t (ec83087_5791_1_1574 m) ec83087_5791_1_1365 ec83087_5791_1_2864 ec83087_5791_1_2808 (ec83087_5791_1_7802 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7833 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_4031 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3955 ec83087_5791_1_4031) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5192 p m ν t ec83087_5791_1_3955 ec83087_5791_1_4031 Bool.false Bool.false (ec83087_5791_1_7805 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7836 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) ec83087_5791_1_4818 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.add ec83087_5791_1_4736 ec83087_5791_1_4818) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4664 p m t ec83087_5791_1_4736 ec83087_5791_1_4818 Bool.true Bool.true (ec83087_5791_1_7819 p m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7854 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_289 ν) (ec83087_5791_1_1963 m t)) (Nat.add ec83087_5791_1_2977 ec83087_5791_1_2811) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6789 p m ν t (ec83087_5791_1_6988 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7860 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_836 (ec83087_5791_1_3193 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_836 (ec83087_5791_1_1381 p) (ec83087_5791_1_3193 p) (ec83087_5791_1_7829 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7887 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_612 (ec83087_5791_1_2917 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_612 (ec83087_5791_1_410 p) (ec83087_5791_1_2917 p) (ec83087_5791_1_7860 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7906 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1601 p) ec83087_5791_1_221)) (Nat.add ec83087_5791_1_3683 ec83087_5791_1_2979) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5575 p m ν t (ec83087_5791_1_7724 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7907 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_311 ec83087_5791_1_142) (Nat.add ec83087_5791_1_2865 ec83087_5791_1_2868) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7005 p m ν t (ec83087_5791_1_6894 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7910 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) ec83087_5791_1_1289 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 ec83087_5791_1_425) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t ec83087_5791_1_425 ec83087_5791_1_1289 (ec83087_5791_1_2338 p) (ec83087_5791_1_7887 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7911 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_425 (ec83087_5791_1_2338 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_425 ec83087_5791_1_1289 (ec83087_5791_1_2338 p) (ec83087_5791_1_7887 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7923 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_311 ec83087_5791_1_142) (Nat.add ec83087_5791_1_2862 ec83087_5791_1_2881) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7018 p m ν t (ec83087_5791_1_6912 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7928 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1383 p) (ec83087_5791_1_1320 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2907 ec83087_5791_1_2795) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6929 p m ν t (ec83087_5791_1_7015 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7929 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2907 ec83087_5791_1_2795) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7928 p m ν t (ec83087_5791_1_1313 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7930 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5204 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_262 m) ec83087_5791_1_1345) (Nat.add ec83087_5791_1_3117 ec83087_5791_1_2518) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6500 p m ν t (ec83087_5791_1_7372 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7932 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (ec83087_5791_1_2462 m ν t) ec83087_5791_1_3563 → @LT.lt Real Real.instLT (ec83087_5791_1_1715 p) (ec83087_5791_1_2462 m ν t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4178 ec83087_5791_1_3563) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5319 p m ν t (ec83087_5791_1_1715 p) (ec83087_5791_1_2462 m ν t) ec83087_5791_1_4178 ec83087_5791_1_3563 (ec83087_5791_1_7906 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7938 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_235 ec83087_5791_1_1641 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_235 (ec83087_5791_1_1379 p) ec83087_5791_1_1641 (ec83087_5791_1_7911 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7940 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec83087_5791_1_1289) (Nat.mul (nat_lit 1) ec83087_5791_1_2775) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5327 p m ν t (nat_lit 1) (ec83087_5791_1_7910 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7955 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_5791_1_3887) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5196 p m ν t ec83087_5791_1_3887 Bool.false (nat_lit 9830399) (ec83087_5791_1_7929 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7963 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t) ec83087_5791_1_112 ec83087_5791_1_807 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5311 p m ν t ec83087_5791_1_112 ec83087_5791_1_1270 ec83087_5791_1_807 (ec83087_5791_1_7938 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7970 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1383 p) (ec83087_5791_1_1320 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2900 ec83087_5791_1_2771) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6942 p m ν t (ec83087_5791_1_7078 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7971 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2900 ec83087_5791_1_2771) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7970 p m ν t (ec83087_5791_1_1313 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7972 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_3794 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3904 ec83087_5791_1_3794) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5192 p m ν t ec83087_5791_1_3904 ec83087_5791_1_3794 Bool.false Bool.false (ec83087_5791_1_7955 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7984 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2576 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5309 p m ν t (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2180764680584627599501775473256350867788480)) (ec83087_5791_1_7963 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7985 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ (nat_lit 644264755199)) ec83087_5791_1_3883) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t ec83087_5791_1_3883 Bool.false (nat_lit 644264755199) (ec83087_5791_1_7971 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8012 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_5791_1_280) (Nat.mul (nat_lit 1048576) ec83087_5791_1_2665) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5325 p m ν t (nat_lit 1048576) (ec83087_5791_1_7984 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8015 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_2097 m ν t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3312 ec83087_5791_1_3923) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5697 p m ν t (ec83087_5791_1_7824 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8036 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_2097 m ν t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3307 ec83087_5791_1_3927) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5700 p m ν t (ec83087_5791_1_7854 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8041 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1316 p) ec83087_5791_1_451) (Nat.add ec83087_5791_1_3003 ec83087_5791_1_2397) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6717 p m ν t (ec83087_5791_1_7419 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8057 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4026 ec83087_5791_1_4137) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7438 p m ν t (ec83087_5791_1_6776 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8063 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_4463 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4600 ec83087_5791_1_4463) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5213 p m ν t ec83087_5791_1_4600 ec83087_5791_1_4463 Bool.false Bool.false (ec83087_5791_1_8057 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8069 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real ec83087_5791_1_146 ec83087_5791_1_1289 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2839 ec83087_5791_1_2414) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6967 p m ν t (ec83087_5791_1_7345 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8070 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2839 ec83087_5791_1_2414) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8069 p m ν t (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

omit fit hP hm hL in
private theorem ec83087_5791_1_8071 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real ec83087_5791_1_146 ec83087_5791_1_1289 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2837 ec83087_5791_1_2479) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6983 p m ν t (ec83087_5791_1_7334 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8072 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2837 ec83087_5791_1_2479) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8071 p m ν t (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

omit fit hP hm hL in
private theorem ec83087_5791_1_8089 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LE.le Real Real.instLE ec83087_5791_1_266 ec83087_5791_1_1321 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2902 ec83087_5791_1_2497) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6971 p m ν t (ec83087_5791_1_7371 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8090 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2902 ec83087_5791_1_2497) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8089 p m ν t ec83087_5791_1_966

omit fit hP hm hL in
private theorem ec83087_5791_1_8092 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.mul (Nat.succ (nat_lit 39321599)) ec83087_5791_1_3777) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5196 p m ν t ec83087_5791_1_3777 Bool.false (nat_lit 39321599) (ec83087_5791_1_8070 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8093 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ (nat_lit 2577000038399)) ec83087_5791_1_3789) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t ec83087_5791_1_3789 Bool.false (nat_lit 2577000038399) (ec83087_5791_1_8072 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8098 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ (nat_lit 5033203199)) ec83087_5791_1_3819) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t ec83087_5791_1_3819 Bool.false (nat_lit 5033203199) (ec83087_5791_1_8090 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8102 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_3837 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3803 ec83087_5791_1_3837) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5213 p m ν t ec83087_5791_1_3803 ec83087_5791_1_3837 Bool.false Bool.false (ec83087_5791_1_8093 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8112 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5187 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1305 p) ec83087_5791_1_1365) (Nat.add ec83087_5791_1_2765 ec83087_5791_1_2452) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7086 p m ν t (ec83087_5791_1_7390 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8113 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1382 p) (ec83087_5791_1_706 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2689 ec83087_5791_1_2538) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7183 p m ν t (ec83087_5791_1_7304 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8114 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2689 ec83087_5791_1_2538) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8113 p m ν t (ec83087_5791_1_1190 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_8115 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LT.lt Real Real.instLT (ec83087_5791_1_1715 p) (ec83087_5791_1_2462 m ν t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4178 ec83087_5791_1_3563) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7932 p m ν t (ec83087_5791_1_6097 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8119 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_5791_1_3737) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5196 p m ν t ec83087_5791_1_3737 Bool.false (nat_lit 9830399) (ec83087_5791_1_8114 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8120 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1381 p) (ec83087_5791_1_605 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2655 ec83087_5791_1_2552) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7279 p m ν t (ec83087_5791_1_7249 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8121 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2655 ec83087_5791_1_2552) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8120 p m ν t (ec83087_5791_1_1189 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_8122 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1382 p) (ec83087_5791_1_706 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2685 ec83087_5791_1_2543) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7208 p m ν t (ec83087_5791_1_7336 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8123 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2685 ec83087_5791_1_2543) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8122 p m ν t (ec83087_5791_1_1190 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_8124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.mul (Nat.succ (nat_lit 32212254719999)) ec83087_5791_1_3708) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5196 p m ν t ec83087_5791_1_3708 Bool.false (nat_lit 32212254719999) (ec83087_5791_1_8121 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8125 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ (nat_lit 644254924799)) ec83087_5791_1_3731) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t ec83087_5791_1_3731 Bool.false (nat_lit 644254924799) (ec83087_5791_1_8123 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1381 p) (ec83087_5791_1_605 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2654 ec83087_5791_1_2558) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7295 p m ν t (ec83087_5791_1_7261 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8127 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2654 ec83087_5791_1_2558) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8126 p m ν t (ec83087_5791_1_1189 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_8132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_3965 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3745 ec83087_5791_1_3965) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5192 p m ν t ec83087_5791_1_3745 ec83087_5791_1_3965 Bool.false Bool.false (ec83087_5791_1_8124 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ (nat_lit 2955384176246783999)) ec83087_5791_1_3707) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t ec83087_5791_1_3707 Bool.false (nat_lit 2955384176246783999) (ec83087_5791_1_8127 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8134 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_4008 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3769 ec83087_5791_1_4008) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5213 p m ν t ec83087_5791_1_3769 ec83087_5791_1_4008 Bool.false Bool.false (ec83087_5791_1_8125 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8142 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_3964 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3746 ec83087_5791_1_3964) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5213 p m ν t ec83087_5791_1_3746 ec83087_5791_1_3964 Bool.false Bool.false (ec83087_5791_1_8133 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_289 ν) (ec83087_5791_1_1963 m t)) (Nat.add ec83087_5791_1_3281 ec83087_5791_1_3128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7196 p m ν t (ec83087_5791_1_7471 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8146 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1379 p) (ec83087_5791_1_538 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2549 ec83087_5791_1_2427) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7349 p m ν t (ec83087_5791_1_7302 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8147 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2549 ec83087_5791_1_2427) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8146 p m ν t (ec83087_5791_1_1191 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_8154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.mul (Nat.succ (nat_lit 65535)) ec83087_5791_1_3626) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5196 p m ν t ec83087_5791_1_3626 Bool.false (nat_lit 65535) (ec83087_5791_1_8147 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8161 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_1379 p) (ec83087_5791_1_538 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2537 ec83087_5791_1_2395) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7377 p m ν t (ec83087_5791_1_7365 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8162 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2537 ec83087_5791_1_2395) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8161 p m ν t (ec83087_5791_1_1191 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_8170 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ (nat_lit 4295032831)) ec83087_5791_1_3600) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t ec83087_5791_1_3600 Bool.false (nat_lit 4295032831) (ec83087_5791_1_8162 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8176 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LT.lt Real Real.instLT ec83087_5791_1_1359 ec83087_5791_1_518 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2465 ec83087_5791_1_2410) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7423 p m ν t (ec83087_5791_1_7417 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8177 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2465 ec83087_5791_1_2410) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8176 p m ν t OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

omit fit hP hm hL in
private theorem ec83087_5791_1_8178 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LT.lt Real Real.instLT ec83087_5791_1_1359 ec83087_5791_1_518 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2502 ec83087_5791_1_2402) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7409 p m ν t (ec83087_5791_1_7447 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8179 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2502 ec83087_5791_1_2402) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8178 p m ν t OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

omit fit hP hm hL in
private theorem ec83087_5791_1_8183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.mul (Nat.succ (nat_lit 803327)) ec83087_5791_1_3548) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5196 p m ν t ec83087_5791_1_3548 Bool.true (nat_lit 803327) (ec83087_5791_1_8177 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ (nat_lit 46205001983)) ec83087_5791_1_3557) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t ec83087_5791_1_3557 Bool.true (nat_lit 46205001983) (ec83087_5791_1_8179 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_3972 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3578 ec83087_5791_1_3972) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5192 p m ν t ec83087_5791_1_3578 ec83087_5791_1_3972 Bool.true Bool.false (ec83087_5791_1_8183 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_3968 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3621 ec83087_5791_1_3968) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5213 p m ν t ec83087_5791_1_3621 ec83087_5791_1_3968 Bool.true Bool.false (ec83087_5791_1_8185 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real (ec83087_5791_1_2219 m ν t) (ec83087_5791_1_2097 m ν t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3625 ec83087_5791_1_4083) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5899 p m ν t (ec83087_5791_1_8145 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LT.lt Real Real.instLT (ec83087_5791_1_729 t) (ec83087_5791_1_1876 m t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3177 ec83087_5791_1_3038) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7515 p m ν t (ec83087_5791_1_7612 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LE.le Real Real.instLE (ec83087_5791_1_1889 m t) (ec83087_5791_1_411 m ec83087_5791_1_1345) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2782 ec83087_5791_1_3896) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7080 p m ν t (ec83087_5791_1_7930 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real ec83087_5791_1_150 ec83087_5791_1_837 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2740 ec83087_5791_1_3918) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7147 p m ν t (ec83087_5791_1_7907 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2740 ec83087_5791_1_3918) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8246 p m ν t ec83087_5791_1_941

omit fit hP hm hL in
private theorem ec83087_5791_1_8254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.mul (Nat.succ (nat_lit 19660799)) ec83087_5791_1_4247) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5196 p m ν t ec83087_5791_1_4247 Bool.false (nat_lit 19660799) (ec83087_5791_1_8247 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Real ec83087_5791_1_150 ec83087_5791_1_837 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2725 ec83087_5791_1_3915) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7165 p m ν t (ec83087_5791_1_7923 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_2725 ec83087_5791_1_3915) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8257 p m ν t ec83087_5791_1_941

omit fit hP hm hL in
private theorem ec83087_5791_1_8263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3955 ec83087_5791_1_4031) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7833 p m ν t (ec83087_5791_1_7315 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ (nat_lit 1288500019199)) ec83087_5791_1_4248) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t ec83087_5791_1_4248 Bool.false (nat_lit 1288500019199) (ec83087_5791_1_8258 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_4510 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_4528 ec83087_5791_1_4510) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5192 p m ν t ec83087_5791_1_4528 ec83087_5791_1_4510 Bool.false Bool.false (ec83087_5791_1_8263 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_3900 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4261 ec83087_5791_1_3900) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5213 p m ν t ec83087_5791_1_4261 ec83087_5791_1_3900 Bool.false Bool.false (ec83087_5791_1_8266 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (Nat.add ec83087_5791_1_5411 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec83087_5791_1_3101) ec83087_5791_1_3038)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) ec83087_5791_1_5411 s → @LE.le Real Real.instLE (ec83087_5791_1_1876 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_5791_1_144 m)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7779 p m ν t (ec83087_5791_1_7572 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (Nat.add ec83087_5791_1_5411 (Nat.mul (Nat.succ (nat_lit 74)) (Nat.add (Nat.mul (nat_lit 4) ec83087_5791_1_3101) ec83087_5791_1_3038)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) ec83087_5791_1_5411 s → @LE.le Real Real.instLE (ec83087_5791_1_1876 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_5791_1_144 m)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8283 p m ν t (nat_lit 74)

omit fit hP hm hL in
private theorem ec83087_5791_1_8285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) ec83087_5791_1_5411 s → @LE.le Real Real.instLE (ec83087_5791_1_1876 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_5791_1_144 m)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8284 p m ν t ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_5791_1_8286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2180764680584627599501775473256350867788480) ec83087_5791_1_2576 (ec83087_5791_1_5300 p m ν t)) ec83087_5791_1_5411 Bool.true → @LE.le Real Real.instLE (ec83087_5791_1_1876 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_5791_1_144 m)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8285 p m ν t Bool.true

omit fit hP hm hL in
private theorem ec83087_5791_1_8298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_4133 ec83087_5791_1_3768) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_6813 p m ν t (ec83087_5791_1_8119 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LE.le Real Real.instLE (ec83087_5791_1_1963 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1305 p) ec83087_5791_1_1365) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2831 ec83087_5791_1_3722) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7013 p m ν t (ec83087_5791_1_8112 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LT.lt Real Real.instLT (ec83087_5791_1_1434 p) (ec83087_5791_1_1535 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2495 ec83087_5791_1_3829) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7396 p m ν t (ec83087_5791_1_8041 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_2495 ec83087_5791_1_3829) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8342 p m ν t (ec83087_5791_1_1703 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_8346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_2482 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_4155 ec83087_5791_1_2482) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5192 p m ν t ec83087_5791_1_4155 ec83087_5791_1_2482 Bool.true Bool.true (ec83087_5791_1_8343 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1889 m t) ec83087_5791_1_451) (Nat.add ec83087_5791_1_3063 ec83087_5791_1_2696) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7609 p m ν t (ec83087_5791_1_8012 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5310 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1574 m) ec83087_5791_1_1365) (Nat.add ec83087_5791_1_2864 ec83087_5791_1_2808) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7832 p m ν t (ec83087_5791_1_7940 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3769 ec83087_5791_1_4008) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8134 p m ν t (ec83087_5791_1_7549 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_4019 ec83087_5791_1_3678) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7563 p m ν t (ec83087_5791_1_8154 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_4432 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_4445 ec83087_5791_1_4432) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5192 p m ν t ec83087_5791_1_4445 ec83087_5791_1_4432 Bool.false Bool.false (ec83087_5791_1_8428 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3745 ec83087_5791_1_3965) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8132 p m ν t (ec83087_5791_1_7672 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4024 ec83087_5791_1_3649) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7589 p m ν t (ec83087_5791_1_8170 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3746 ec83087_5791_1_3964) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8142 p m ν t (ec83087_5791_1_7697 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_4429 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4440 ec83087_5791_1_4429) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5213 p m ν t ec83087_5791_1_4440 ec83087_5791_1_4429 Bool.false Bool.false (ec83087_5791_1_8439 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3904 ec83087_5791_1_3794) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7972 p m ν t (ec83087_5791_1_8092 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_3578 ec83087_5791_1_3972) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8190 p m ν t (ec83087_5791_1_7698 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8464 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3621 ec83087_5791_1_3968) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8191 p m ν t (ec83087_5791_1_7721 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_4009 ec83087_5791_1_4259) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7558 p m ν t (ec83087_5791_1_8254 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_4419 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_4619 ec83087_5791_1_4419) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5192 p m ν t ec83087_5791_1_4619 ec83087_5791_1_4419 Bool.false Bool.false (ec83087_5791_1_8471 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_3803 ec83087_5791_1_3837) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8102 p m ν t (ec83087_5791_1_8098 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_4155 ec83087_5791_1_2482) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8346 p m ν t (ec83087_5791_1_7498 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_4408 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_4369 ec83087_5791_1_4408) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5192 p m ν t ec83087_5791_1_4369 ec83087_5791_1_4408 Bool.true Bool.true (ec83087_5791_1_8497 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LT.lt Real Real.instLT (ec83087_5791_1_2002 m t) (ec83087_5791_1_2100 m t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3154 ec83087_5791_1_3917) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7571 p m ν t (ec83087_5791_1_8363 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4261 ec83087_5791_1_3900) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8270 p m ν t (ec83087_5791_1_7985 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_4401 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4602 ec83087_5791_1_4401) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5213 p m ν t ec83087_5791_1_4602 ec83087_5791_1_4401 Bool.false Bool.false (ec83087_5791_1_8523 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @LE.le Real Real.instLE (ec83087_5791_1_1889 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1574 m) ec83087_5791_1_1365) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3062 ec83087_5791_1_3884) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_7610 p m ν t (ec83087_5791_1_8392 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_3154 ec83087_5791_1_3917) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8518 p m ν t (ec83087_5791_1_5641 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_5791_1_4333) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5322 p m ν t ec83087_5791_1_4333 Bool.true (nat_lit 9830399) (ec83087_5791_1_8531 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) ec83087_5791_1_4682 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add ec83087_5791_1_4336 ec83087_5791_1_4682) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5317 p m ν t ec83087_5791_1_4336 ec83087_5791_1_4682 Bool.true Bool.false (ec83087_5791_1_8532 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4600 ec83087_5791_1_4463) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8063 p m ν t (ec83087_5791_1_8417 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) ec83087_5791_1_4846 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4860 ec83087_5791_1_4846) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5213 p m ν t ec83087_5791_1_4860 ec83087_5791_1_4846 Bool.false Bool.false (ec83087_5791_1_8564 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_4528 ec83087_5791_1_4510) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8269 p m ν t (ec83087_5791_1_8298 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_4863 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_4857 ec83087_5791_1_4863) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5192 p m ν t ec83087_5791_1_4857 ec83087_5791_1_4863 Bool.false Bool.false (ec83087_5791_1_8573 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_4445 ec83087_5791_1_4432) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8434 p m ν t (ec83087_5791_1_8435 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4440 ec83087_5791_1_4429) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8444 p m ν t (ec83087_5791_1_8440 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_4619 ec83087_5791_1_4419) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8476 p m ν t (ec83087_5791_1_8449 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_4369 ec83087_5791_1_4408) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8502 p m ν t (ec83087_5791_1_8459 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_4806 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_4759 ec83087_5791_1_4806) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5192 p m ν t ec83087_5791_1_4759 ec83087_5791_1_4806 Bool.true Bool.false (ec83087_5791_1_8610 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4602 ec83087_5791_1_4401) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8524 p m ν t (ec83087_5791_1_8481 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_4857 ec83087_5791_1_4863) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8574 p m ν t (ec83087_5791_1_8606 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add ec83087_5791_1_4860 ec83087_5791_1_4846) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8569 p m ν t (ec83087_5791_1_8614 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_4759 ec83087_5791_1_4806) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8611 p m ν t (ec83087_5791_1_8598 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8662 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_5145 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_5081 ec83087_5791_1_5145) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5192 p m ν t ec83087_5791_1_5081 ec83087_5791_1_5145 Bool.true Bool.false (ec83087_5791_1_8661 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_5081 ec83087_5791_1_5145) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8662 p m ν t (ec83087_5791_1_8649 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) ec83087_5791_1_5353 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add ec83087_5791_1_5330 ec83087_5791_1_5353) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5192 p m ν t ec83087_5791_1_5330 ec83087_5791_1_5353 Bool.true Bool.true (ec83087_5791_1_8677 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8774 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_424 d) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3130 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_8775 :
    ∀ (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t)) (ec83087_5791_1_1876 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_424 ec83087_5791_1_103) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_4637 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_8777 :
    ∀ (m : Nat) (t : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3107 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3107 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3143 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_8778 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3122 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_8779 :
    ∀ (m : Nat) (t : Int), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1876 m t) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_5389 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_8780 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) ec83087_5791_1_103 (ec83087_5791_1_1632 m) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_4638 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_8783 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_424 d) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3114 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_8784 :
    ∀ (m : Nat) (t : Int) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec83087_5791_1_1876 m t)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec83087_5791_1_1876 m t))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec83087_5791_1_1876 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_1990 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_8787 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6338253001141147008514342539257448800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6338253001141147008514342539257448800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6338253001141147008514342539257448800) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1506 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4654 p m t

omit fit hP hm hL in
private theorem ec83087_5791_1_8795 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4665 p m t

omit fit hP hm hL in
private theorem ec83087_5791_1_8799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6338253001141147008514342539257448800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6338253001141147008514342539257448800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6338253001141147008514342539257448800) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1506 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_4655 p m t

omit fit hP hm hL in
private theorem ec83087_5791_1_8806 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5196 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8818 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5213 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5322 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8828 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5192 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8875 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5317 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8902 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5207 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8960 :
    ∀ (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t)) (ec83087_5791_1_1876 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_424 ec83087_5791_1_103) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8775 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_8962 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_424 d) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8783 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_8963 :
    ∀ (m : Nat) (t : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3107 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3107 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8777 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_8964 :
    ∀ (m : Nat) (t : Int), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1876 m t) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8779 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_8966 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) ec83087_5791_1_103 (ec83087_5791_1_1632 m) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8780 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_8968 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_424 d) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8774 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_8970 :
    ∀ (m : Nat) (t : Int) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec83087_5791_1_1876 m t)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec83087_5791_1_1876 m t))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec83087_5791_1_1876 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8784 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_8971 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8778 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_8972 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6338253001141147008514342539257448800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6338253001141147008514342539257448800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6338253001141147008514342539257448800) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1506 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_8799 p m t

omit fit hP hm hL in
private theorem ec83087_5791_1_8977 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_8795 p m t

omit fit hP hm hL in
private theorem ec83087_5791_1_8982 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6338253001141147008514342539257448800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6338253001141147008514342539257448800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6338253001141147008514342539257448800) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1506 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_8787 p m t

omit fit hP hm hL in
private theorem ec83087_5791_1_8988 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8902 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8997 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8806 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9029 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8820 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9033 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8875 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9041 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8828 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9066 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8818 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9120 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_424 d) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8962 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_9121 :
    ∀ (m : Nat) (t : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3107 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3107 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8963 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_9122 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_424 d) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8968 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_9123 :
    ∀ (m : Nat) (t : Int), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1876 m t) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8964 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_9124 :
    ∀ (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t)) (ec83087_5791_1_1876 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_424 ec83087_5791_1_103) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8960 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_9125 :
    ∀ (m : Nat) (t : Int) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec83087_5791_1_1876 m t)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec83087_5791_1_1876 m t))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec83087_5791_1_1876 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8970 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_9128 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8971 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_9130 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) ec83087_5791_1_103 (ec83087_5791_1_1632 m) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8966 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_9131 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6338253001141147008514342539257448800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6338253001141147008514342539257448800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6338253001141147008514342539257448800) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1506 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_8972 p m t

omit fit hP hm hL in
private theorem ec83087_5791_1_9132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_8977 p m t

omit fit hP hm hL in
private theorem ec83087_5791_1_9133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6338253001141147008514342539257448800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6338253001141147008514342539257448800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6338253001141147008514342539257448800) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1506 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_8982 p m t

omit fit hP hm hL in
private theorem ec83087_5791_1_9136 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_9041 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9137 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8988 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9138 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8997 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_9029 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_9066 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9141 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_9033 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9170 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_4658 p m t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_9132 p m t

omit fit hP hm hL in
private theorem ec83087_5791_1_9171 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6338253001141147008514342539257448800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6338253001141147008514342539257448800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6338253001141147008514342539257448800) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_1506 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_9133 p m t

omit fit hP hm hL in
private theorem ec83087_5791_1_9172 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6338253001141147008514342539257448800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6338253001141147008514342539257448800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6338253001141147008514342539257448800) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_1506 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) ↦ ec83087_5791_1_9131 p m t

omit fit hP hm hL in
private theorem ec83087_5791_1_9173 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_9138 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9174 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5187 p m ν t) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_9136 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9177 :
    ∀ (m : Nat) (t : Int), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1876 m t) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_9123 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_9179 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_424 d) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_9122 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_9180 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) ec83087_5791_1_103 (ec83087_5791_1_1632 m) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_9130 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_9181 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_424 d) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_9120 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_9182 :
    ∀ (m : Nat) (t : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3107 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3107 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_9121 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_9183 :
    ∀ (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t)) (ec83087_5791_1_1876 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_424 ec83087_5791_1_103) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_9124 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_9184 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_9128 m t

omit fit hP hm hL in
private theorem ec83087_5791_1_9185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_9140 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_9139 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5310 p m ν t) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_9141 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5204 p m ν t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_9137 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec83087_5791_1_8890 p m ν ℓ) (ec83087_5791_1_1534 p) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_154 ν) (ec83087_5791_1_1889 m t))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_154 ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1889 m t))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (h : Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec83087_5791_1_8890 p m ν ℓ) (ec83087_5791_1_1534 p)) ↦ ec83087_5791_1_9165_q842 p m ν ℓ t h h_1

omit fit hP hm hL in
private theorem ec83087_5791_1_9190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec83087_5791_1_8890 p m ν ℓ) (ec83087_5791_1_1534 p) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_2168 m ν t) (ec83087_5791_1_144 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_2168 m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_144 m))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (h : Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec83087_5791_1_8890 p m ν ℓ) (ec83087_5791_1_1534 p)) ↦ ec83087_5791_1_9166_q842 p m ν ℓ t h h_1

omit fit hP hm hL in
private theorem ec83087_5791_1_9192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat), OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → ∀ (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec83087_5791_1_8890 p m ν ℓ) (ec83087_5791_1_1534 p) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_154 ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1884 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (fit : OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (h : Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec83087_5791_1_8890 p m ν ℓ) (ec83087_5791_1_1534 p)) ↦ ec83087_5791_1_9167_q842 p m ν fit ℓ t h h_1

omit fit hP hm hL in
private theorem ec83087_5791_1_9193_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → ∀ (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), @LE.le Real Real.instLE (@abs Real Real.lattice Real.instAddGroup (@Int.cast Real Real.instIntCast t)) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) → Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec83087_5791_1_8890 p m ν ℓ) (ec83087_5791_1_1534 p) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec83087_5791_1_9079 p m ν ℓ) (ec83087_5791_1_1534 p) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (hm : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (fit : OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (ht : @LE.le Real Real.instLE (@abs Real Real.lattice Real.instAddGroup (@Int.cast Real Real.instIntCast t)) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (h : Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec83087_5791_1_8890 p m ν ℓ) (ec83087_5791_1_1534 p)) (h_2 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec83087_5791_1_9079 p m ν ℓ) (ec83087_5791_1_1534 p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard_q842 (ec83087_5791_1_9127 m t) (ec83087_5791_1_729 t) (fun (h_3 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_5791_1_9127 m t) (ec83087_5791_1_729 t)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 23768448754279301208141808232672993280) ec83087_5791_1_2331 (ec83087_5791_1_5177 p m ν t) (Nat.add ec83087_5791_1_5330 ec83087_5791_1_5353) (ec83087_5791_1_8678 p m ν t (ec83087_5791_1_8652_q842 p m ν t (ec83087_5791_1_9174 p m ν t ec83087_5791_1_4900 ec83087_5791_1_4995 Bool.true Bool.true (ec83087_5791_1_8445_q842 p m ν t (ec83087_5791_1_7855_q842 p m ν hm t (ec83087_5791_1_9173 p m ν t ec83087_5791_1_4046 Bool.false (nat_lit 9830399) (ec83087_5791_1_7166 p m ν t (ec83087_5791_1_9167_q842 p m ν fit ℓ t h h_1))))) (ec83087_5791_1_9174 p m ν t ec83087_5791_1_4766 ec83087_5791_1_4717 Bool.false Bool.true (ec83087_5791_1_9174 p m ν t ec83087_5791_1_4427 ec83087_5791_1_4364 Bool.false Bool.false (ec83087_5791_1_9173 p m ν t ec83087_5791_1_4425 Bool.false (nat_lit 9830399) (ec83087_5791_1_7309 p m ν t (ec83087_5791_1_9166_q842 p m ν ℓ t h h_1))) (ec83087_5791_1_9173 p m ν t ec83087_5791_1_4357 Bool.false (nat_lit 9830399) (ec83087_5791_1_8015 p m ν t (ec83087_5791_1_9165_q842 p m ν ℓ t h h_1)))) (ec83087_5791_1_9174 p m ν t ec83087_5791_1_4393 ec83087_5791_1_4177 Bool.true Bool.false (ec83087_5791_1_9173 p m ν t ec83087_5791_1_4387 Bool.true (nat_lit 9830399) (ec83087_5791_1_7731 p m ν t (ec83087_5791_1_9168_q842 p m ν ℓ t h h_1 h_2))) (ec83087_5791_1_9173 p m ν t ec83087_5791_1_4165 Bool.false (nat_lit 9830399) (ec83087_5791_1_8335 p m ν t (ec83087_5791_1_5639 p m t (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 6338253001141147008514342539257448800) ec83087_5791_1_1506 (ec83087_5791_1_4633 p m t) (Nat.add ec83087_5791_1_4736 ec83087_5791_1_4818) (ec83087_5791_1_9169 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5791_1_1250 p)) (ec83087_5791_1_1528 ec83087_5791_1_1298) (Nat.mul (nat_lit 2) ec83087_5791_1_2153) (ec83087_5791_1_9172 p m t ec83087_5791_1_1298 (ec83087_5791_1_9169 m t) (ec83087_5791_1_4331 p) (ec83087_5791_1_5338 p m t)) (ec83087_5791_1_4660 p m t (ec83087_5791_1_1250 p) ec83087_5791_1_2153 (nat_lit 2) (ec83087_5791_1_9171 p m t ec83087_5791_1_1450 (ec83087_5791_1_1250 p) (ec83087_5791_1_4594 p m t) (ec83087_5791_1_4657 p m t))) (nat_lit 99) ((by decide +kernel)) Bool.true (ec83087_5791_1_7836 p m t (ec83087_5791_1_6644 p m t (ec83087_5791_1_7287 p m t (ec83087_5791_1_4664 p m t ec83087_5791_1_3171 ec83087_5791_1_3644 Bool.false Bool.false (ec83087_5791_1_9170 p m t ec83087_5791_1_3119 Bool.false (nat_lit 99) (ec83087_5791_1_4668 p m t (ec83087_5791_1_724 t) (ec83087_5791_1_1319 p) ec83087_5791_1_2040 ec83087_5791_1_2070 (ec83087_5791_1_9171 p m t ec83087_5791_1_1374 (ec83087_5791_1_724 t) (ec83087_5791_1_4461 p m t) (ec83087_5791_1_5298 p m t)) (ec83087_5791_1_9172 p m t ec83087_5791_1_1428 (ec83087_5791_1_1319 p) (ec83087_5791_1_4512 p m t) (ec83087_5791_1_5127 p m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le_q842 Bool.false (ec83087_5791_1_457 t) (ec83087_5791_1_1279 p) ht (ec83087_5791_1_312 t) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1250 p) (ec83087_5791_1_1319 p) (ec83087_5791_1_732 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_5791_1_1319 p) (ec83087_5791_1_1250 p) (ec83087_5791_1_1285 p)))))) (ec83087_5791_1_9170 p m t ec83087_5791_1_3604 Bool.false (nat_lit 99) (ec83087_5791_1_5675 p m t (ec83087_5791_1_9125 m t (ec83087_5791_1_457 t) (ec83087_5791_1_9123 m t) h_3)))))))))))))))) ((by decide +kernel))) fun (h_3 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec83087_5791_1_729 t) (ec83087_5791_1_9127 m t)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 2180688621548613905737599514169592395304960) ec83087_5791_1_2316 (ec83087_5791_1_5180 p m ν t) (Nat.add ec83087_5791_1_5331 ec83087_5791_1_5355) (ec83087_5791_1_9185 p m ν t ec83087_5791_1_5331 ec83087_5791_1_5355 Bool.true Bool.true (ec83087_5791_1_9185 p m ν t ec83087_5791_1_5086 ec83087_5791_1_5140 Bool.true Bool.false (ec83087_5791_1_9185 p m ν t ec83087_5791_1_4780 ec83087_5791_1_4804 Bool.true Bool.false (ec83087_5791_1_9185 p m ν t ec83087_5791_1_4411 ec83087_5791_1_4413 Bool.true Bool.true (ec83087_5791_1_9185 p m ν t ec83087_5791_1_4264 ec83087_5791_1_2486 Bool.false Bool.true (ec83087_5791_1_9188 p m ν t ec83087_5791_1_4250 Bool.false (nat_lit 9830399) (ec83087_5791_1_8241 p m ν t (ec83087_5791_1_190 (nat_lit 2) (ec83087_5791_1_9175 m t) (ec83087_5791_1_144 m) (ec83087_5791_1_9177 m t) (ec83087_5791_1_8286 p m ν t (ec83087_5791_1_8682_q842 p m ν t (ec83087_5791_1_8676_q842 p m ν t (ec83087_5791_1_9187 p m ν t ec83087_5791_1_5114 ec83087_5791_1_5151 Bool.true Bool.true (ec83087_5791_1_8557_q842 p m ν t (ec83087_5791_1_8535 p m ν t (ec83087_5791_1_8059_q842 p m ν hm t (ec83087_5791_1_9186 p m ν t ec83087_5791_1_4239 Bool.false (nat_lit 644245094399) (ec83087_5791_1_7614 p m ν t (ec83087_5791_1_9192 p m ν fit ℓ t h h_1)))))) (ec83087_5791_1_9187 p m ν t ec83087_5791_1_4854 ec83087_5791_1_4885 Bool.false Bool.true (ec83087_5791_1_9187 p m ν t ec83087_5791_1_4556 ec83087_5791_1_4495 Bool.false Bool.false (ec83087_5791_1_9186 p m ν t ec83087_5791_1_4552 Bool.false (nat_lit 644245094399) (ec83087_5791_1_7718 p m ν t (ec83087_5791_1_9190 p m ν ℓ t h h_1))) (ec83087_5791_1_9186 p m ν t ec83087_5791_1_4489 Bool.false (nat_lit 644245094399) (ec83087_5791_1_8220 p m ν t (ec83087_5791_1_9189 p m ν ℓ t h h_1)))) (ec83087_5791_1_9187 p m ν t ec83087_5791_1_4509 ec83087_5791_1_4641 Bool.true Bool.true (ec83087_5791_1_9186 p m ν t ec83087_5791_1_4506 Bool.true (nat_lit 644245094399) (ec83087_5791_1_8115 p m ν t (ec83087_5791_1_9191_q842 p m ν ℓ t h h_1 h_2))) (ec83087_5791_1_9187 p m ν t ec83087_5791_1_4041 ec83087_5791_1_4319 Bool.true Bool.false (ec83087_5791_1_9186 p m ν t ec83087_5791_1_4033 Bool.true (nat_lit 74) (ec83087_5791_1_8238 p m ν t h_3)) (ec83087_5791_1_9186 p m ν t ec83087_5791_1_4310 Bool.false (nat_lit 9830399) (ec83087_5791_1_8529 p m ν t (ec83087_5791_1_9125 m t (ec83087_5791_1_1526 m) (ec83087_5791_1_9177 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 24) ec83087_5791_1_424 (ec83087_5791_1_2990 m t) (Nat.add ec83087_5791_1_1689 ec83087_5791_1_1452) (ec83087_5791_1_9175 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5791_1_1526 m)) ec83087_5791_1_851 (Nat.mul (nat_lit 2) ec83087_5791_1_578) (ec83087_5791_1_9183 m t) (ec83087_5791_1_9182 m t (ec83087_5791_1_1526 m) ec83087_5791_1_578 (nat_lit 2) (ec83087_5791_1_9179 m t (nat_lit 1) (ec83087_5791_1_1526 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec83087_5791_1_9180 m t))) (nat_lit 0) ((by decide +kernel)) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_9178 m t) ec83087_5791_1_1689 ec83087_5791_1_1452 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_9178 m t) ec83087_5791_1_1626 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_5791_1_9178 m t) (ec83087_5791_1_9175 m t) (ec83087_5791_1_1727 m t) ec83087_5791_1_754 ec83087_5791_1_1372 (ec83087_5791_1_9179 m t ec83087_5791_1_103 (ec83087_5791_1_9175 m t) (ec83087_5791_1_1632 m) (ec83087_5791_1_4367 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5791_1_9178 m t) (ec83087_5791_1_1526 m) (ec83087_5791_1_457 t) ec83087_5791_1_595 ec83087_5791_1_1027 (ec83087_5791_1_9181 m t (nat_lit 1) (ec83087_5791_1_1526 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec83087_5791_1_9180 m t)) (ec83087_5791_1_9181 m t ec83087_5791_1_241 (ec83087_5791_1_457 t) (ec83087_5791_1_9176 m t) (ec83087_5791_1_9184 m t))) (ec83087_5791_1_1709 m t))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_9178 m t) (ec83087_5791_1_729 t) (ec83087_5791_1_9175 m t) ec83087_5791_1_1118 ec83087_5791_1_851 (ec83087_5791_1_9182 m t (ec83087_5791_1_457 t) ec83087_5791_1_973 (nat_lit 2) (ec83087_5791_1_9179 m t ec83087_5791_1_241 (ec83087_5791_1_457 t) (ec83087_5791_1_9176 m t) (ec83087_5791_1_9184 m t))) (ec83087_5791_1_9183 m t) h_3)))))))))))))))) (ec83087_5791_1_7512 p m ν t)) (ec83087_5791_1_8464 p m ν t)) (ec83087_5791_1_8600 p m ν t)) (ec83087_5791_1_8653 p m ν t)) (ec83087_5791_1_8660_q842 p m ν t (ec83087_5791_1_8622_q842 p m ν hm t (ec83087_5791_1_9185 p m ν t ec83087_5791_1_4712 ec83087_5791_1_4752 Bool.false Bool.true (ec83087_5791_1_9185 p m ν t ec83087_5791_1_4060 ec83087_5791_1_4428 Bool.false Bool.false (ec83087_5791_1_9188 p m ν t ec83087_5791_1_4044 Bool.false (nat_lit 644245094399) (ec83087_5791_1_7191 p m ν t (ec83087_5791_1_9192 p m ν fit ℓ t h h_1))) (ec83087_5791_1_9188 p m ν t ec83087_5791_1_4421 Bool.false (nat_lit 644245094399) (ec83087_5791_1_7338 p m ν t (ec83087_5791_1_9190 p m ν ℓ t h h_1)))) (ec83087_5791_1_9185 p m ν t ec83087_5791_1_4363 ec83087_5791_1_4392 Bool.false Bool.true (ec83087_5791_1_9188 p m ν t ec83087_5791_1_4359 Bool.false (nat_lit 644245094399) (ec83087_5791_1_8036 p m ν t (ec83087_5791_1_9189 p m ν ℓ t h h_1))) (ec83087_5791_1_9188 p m ν t ec83087_5791_1_4388 Bool.true (nat_lit 644245094399) (ec83087_5791_1_7754 p m ν t (ec83087_5791_1_9191_q842 p m ν ℓ t h h_1 h_2)))))))) ((by decide +kernel))

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9193_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9193_q842_oai
